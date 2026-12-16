module

public import HartshorneC.FullPrimeArrangement
public import HartshorneC.FullPrimeCurveVanishing
public import HartshorneC.PinchCurveDimension

/-! Connectedness and dimension of smooth high Cartier members. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Divisors Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace HartshorneC.Full

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem bijective_appTop_of_vanishing {Z S : Scheme} (i : Z ⟶ S) [IsClosedImmersion i]
    (h₀ : Subsingleton (Ext.{0} S.unitModule (immersionIdeal i) 0))
    (h₁ : Subsingleton (Ext.{0} S.unitModule (immersionIdeal i) 1)) :
    Function.Bijective i.appTop.hom := by
  let p := Scheme.Modules.unitToPushforwardUnit i
  let E := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have he : E.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance
    (Stacks.AlgebraicGeometry.ClosedImmersionTFAE.epi_unitToPushforwardObjUnit_of_isClosedImmersion i)
  refine ⟨?_, surjective_appTop_of_ext_one_left he h₁⟩
  let : Subsingleton (Ext.{0} S.unitModule (kernel p) 0) := h₀
  have hsub : Subsingleton (S.unitModule ⟶ kernel p) := Ext.homEquiv₀.symm.subsingleton
  let u := (Scheme.Modules.unitHomEquivTop S.unitModule).symm
  intro a b hab
  apply u.symm.injective
  apply sub_eq_zero.mp
  have hw : u.symm a ≫ p = u.symm b ≫ p := by
    apply (Scheme.Modules.unitHomEquivTop _).symm.injective
    change p.app ⊤ (u (u.symm a)) = p.app ⊤ (u (u.symm b))
    rw [u.apply_symm_apply a, u.apply_symm_apply b]
    exact hab
  let w := kernel.lift p (u.symm a - u.symm b) (by rw [Preadditive.sub_comp, hw, sub_self])
  have hw₀ : w = 0 := hsub.elim _ _
  calc
    u.symm a - u.symm b = w ≫ kernel.ι p := (kernel.lift_ι _ _ _).symm
    _ = 0 := by rw [hw₀, zero_comp]

private theorem hypersurface_coeff_surjective {k : Type} [Field k] {d : ℕ}
    (q : grading k d) (hq : (q : Poly k) ≠ 0) :
    Function.Surjective ((projectiveHypersurfaceι q).appTop.hom.comp
      (Stacks.ProjectiveSpace.Cohomology.coeffToGlobalSections k 3)) := by
  let P := polynomialP3 (.of k)
  let i := projectiveHypersurfaceι q
  let p := Scheme.Modules.unitToPushforwardUnit i
  let E := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have he : E.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance
    (Stacks.AlgebraicGeometry.ClosedImmersionTFAE.epi_unitToPushforwardObjUnit_of_isClosedImmersion i)
  let e : E.X₁ ≅ twistingSheaf (grading k) (-(d : ℤ)) := immersionIdealIsoOfForm k 3 d q hq
  have hh : Subsingleton (Ext.{0} P.unitModule E.X₁ 1) :=
    subsingleton_ext_of_iso_target P.unitModule e.symm 1
      (subsingleton_ext_unit_projective_twistingSheaf k 3 (-(d : ℤ)) 1 (by decide) (by decide))
  have hs : Function.Surjective i.appTop.hom := surjective_appTop_of_ext_one_left he hh
  exact hs.comp (Stacks.ProjectiveSpace.Cohomology.bijective_coeffToGlobalSections k 3).2

private theorem geometricallyIntegral_of_vanishing_negativeTwist
    {k : Type} [Field k] {d : ℕ} (q : grading k d) (hq : (q : Poly k) ≠ 0)
    [Nonempty (projectiveHypersurface q)] (C : (projectiveHypersurface q).IdealSheafData)
    [IsEffectiveCartierDivisor C] [Smooth (C.subschemeι ≫ surfaceMap q)]
    (hv : ∀ j : ℕ, j ≤ 1 → Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule (negativeTwist C) j)) :
    GeometricallyIntegral (C.subschemeι ≫ surfaceMap q) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme) (IsIntegral ·) :=
    ⟨fun e h => have := h; IsIntegral.of_isIso e.hom⟩
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let f := algebraMap k K
  let S := projectiveHypersurface q
  let a := GradedRingHom.gradedAddHom (polyRed f) d q
  obtain ⟨g, hg⟩ := projectiveHypersurface_pullback f q
  have hbase := hg.flip.paste_vert (isPullback_projModelToSpec k K 3 f).flip
  have : Flat (Spec.map (CommRingCat.ofHom f)) := flat_specMap_fieldExtension f
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hbase.flip inferInstance
  have ha : (a : Poly K) ≠ 0 :=
    ((MvPolynomial.map_injective f f.injective).ne hq).trans_eq (map_zero _)
  have hspec : Surjective (Spec.map (CommRingCat.ofHom f)) := by
    constructor
    intro x
    exact ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) hbase.flip hspec
  obtain ⟨x, -⟩ := g.surjective (Nonempty.some (inferInstance : Nonempty S))
  let w := pullback.fst g C.subschemeι
  have hw : IsClosedImmersion w := inferInstance
  have hcart := (IsPullback.of_hasPullback g C.subschemeι).flip
  have hwhole := hcart.paste_vert hbase
  have : Smooth (w ≫ surfaceMap a) := MorphismProperty.of_isPullback (P := @Smooth) hwhole inferInstance
  have : IsProper (w ≫ surfaceMap a) := by unfold w surfaceMap; infer_instance
  let N := negativeTwist C
  have : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp (stacksIsInvertible_negativeTwist C)
  let : N.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible N
  let eN : (Scheme.Modules.pullback g).obj N ≅ immersionIdeal w :=
    @immersionIdealFlatBaseChangeIso _ _ _ _ C.subschemeι inferInstance g inferInstance w hw _ hcart
  have hv' (j : ℕ) (hj : j ≤ 1) :
      Subsingleton (Ext.{0} (projectiveHypersurface a).unitModule (immersionIdeal w) j) :=
    subsingleton_ext_of_iso_target _ eN j (subsingleton_ext_unit_of_flat_baseChange hbase N j (hv j hj))
  have hi := bijective_appTop_of_vanishing w (hv' 0 (by decide)) (hv' 1 (by decide))
  let φ : K →+* Γ(pullback g C.subschemeι, ⊤) :=
    w.appTop.hom.comp ((projectiveHypersurfaceι a).appTop.hom.comp
      (Stacks.ProjectiveSpace.Cohomology.coeffToGlobalSections K 3))
  have hs : Function.Surjective φ := hi.2.comp (hypersurface_coeff_surjective a ha)
  have : Nontrivial Γ(projectiveHypersurface a, ⊤) :=
    ((projectiveHypersurface a).presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  have : Nontrivial Γ(pullback g C.subschemeι, ⊤) := hi.1.nontrivial
  have : ConnectedSpace (pullback g C.subschemeι : Scheme) :=
    Stacks.AlgebraicGeometry.ProperGeomConnected.connectedSpace_of_isProper_of_isIdempotentElem
      (w ≫ surfaceMap a) fun y hy => by
        obtain ⟨z, rfl⟩ := hs y
        change φ z * φ z = φ z at hy
        have hz : z * z = z := φ.injective ((φ.map_mul z z).trans hy)
        have hz' : z * (z - 1) = 0 := by rw [mul_sub, hz, mul_one, sub_self]
        rcases mul_eq_zero.mp hz' with hz' | hz'
        · exact Or.inl (hz' ▸ φ.map_zero)
        · exact Or.inr (sub_eq_zero.mp hz' ▸ φ.map_one)
  have : IsIntegral (pullback g C.subschemeι : Scheme) :=
    Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (w ≫ surfaceMap a)
  exact IsIntegral.of_isIso hwhole.isoPullback.hom

/-- For a fixed invertible residual class on a smooth nonempty surface,
a smooth Cartier member of sufficiently high twist is a nonempty smooth
geometrically integral curve. -/
theorem exists_smooth_curve_of_highCartierClass
    {k : Type} [Field k] {d : ℕ} (q : grading k d) (hq : (q : Poly k) ≠ 0)
    [Nonempty (projectiveHypersurface q)] [SmoothOfRelativeDimension 2 (surfaceMap q)]
    (M : (projectiveHypersurface q).Modules) [Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) M] :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n → ∀ C : (projectiveHypersurface q).IdealSheafData,
      ∀ [IsEffectiveCartierDivisor C] [Smooth (C.subschemeι ≫ surfaceMap q)],
      (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅ M) →
      Nonempty C.subscheme ∧ SmoothOfRelativeDimension 1 (C.subschemeι ≫ surfaceMap q) ∧
        GeometricallyIntegral (C.subschemeι ≫ surfaceMap q) := by
  obtain ⟨b, hb⟩ := exists_vanishing_negativeTwist_of_highCartierClass q M
  refine ⟨b, ?_⟩
  intro n hn C hC hsm e
  let f := C.subschemeι ≫ surfaceMap q
  have hgeo : GeometricallyIntegral f := geometricallyIntegral_of_vanishing_negativeTwist q hq C (hb n hn C e)
  have : IsIntegral C.subscheme := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : Smooth (surfaceMap q) := SmoothOfRelativeDimension.smooth 2 (surfaceMap q)
  have : IsIntegral (projectiveHypersurface q) := isIntegral_smooth_projectiveHypersurface q hq
  have hdimC : topologicalKrullDim C.subscheme = (1 : WithBot ℕ∞) :=
    Stacks.Chow.topologicalKrullDim_subscheme_eq_of_isEffectiveCartierDivisor_field (surfaceMap q) C hC
      (d := 1) (by exact smooth_dimension 2 (surfaceMap q))
  refine ⟨inferInstance, ?_, hgeo⟩
  refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f 1 fun x => ?_
  have hpre : f ⁻¹' {f x} = Set.univ := by
    ext z
    change f z = f x ↔ True
    exact ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
  let e : f.fiber (f x) ≃ₜ C.subscheme :=
    (f.fiberHomeo (f x)).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ C.subscheme))
  have he : e (f.asFiber x) = x := by simp [e, Scheme.Hom.asFiber]; rfl
  rw [topologicalKrullDimAt_eq_of_homeomorph e, he]
  exact (topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k _ f
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace C.subscheme) x).trans hdimC

#print axioms exists_smooth_curve_of_highCartierClass

end HartshorneC.Full
