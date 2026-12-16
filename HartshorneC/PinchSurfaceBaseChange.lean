module

public import HartshorneC.PinchSurfaceGeometry

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.Divisors Stacks.ProjectiveCohomology
open Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Factoring through the projective hypersurface is equivalent to
vanishing of the associated twisted section. -/
theorem evalForm_eq_zero_iff_factors_through_hypersurface {R : Type} [CommRing R] {d : ℕ}
    (q : grading R d) {X : Scheme} (i : X ⟶ polynomialP3 (.of R)) :
    evalForm i q = 0 ↔
      ∃ j : X ⟶ projectiveHypersurface q, j ≫ projectiveHypersurfaceι q = i := by
  have : SheafOfModules.IsInvertible (AlgebraicGeometry.Proj (grading R)).sheaf.obj
      (AlgebraicGeometry.Proj (grading R)).ringCatSheaf.property
      (twistingSheafModule (grading R) (d : ℤ)) :=
    algebraicGeometry_isInvertible_twistingSheaf (grading R) (adjoin_degree_one R) d
  exact pullbackSection_eq_zero_iff_factorsThrough_zeroScheme
    (AlgebraicGeometry.Proj (grading R)) (twistingSheafModule (grading R) (d : ℤ))
    (degreeSection (grading R) d q) i

private theorem evalForm_comp_red_eq_zero_iff {A K : Type} [CommRing A] [CommRing K]
    (red : A →+* K) (hred : Function.Surjective red)
    {X : Scheme} (i : X ⟶ polynomialP3 (.of K)) {d : ℕ} (q : grading A d) :
    evalForm (i ≫ modRed red) q = 0 ↔
      evalForm i (GradedRingHom.gradedAddHom (polyRed red) d q) = 0 := by
  let T : (polynomialP3 (.of A)).Modules := twistingSheaf (grading A) (d : ℤ)
  let F : X.Modules := (Scheme.Modules.pullback (i ≫ modRed red)).obj T
  have hc : (𝟙 X) ≫ (i ≫ modRed red) = i ≫ modRed red := Category.id_comp _
  let e := fibreTwistIso red hred hc d
  let E : X.Modules ⥤ ModuleCat (X.ringCatSheaf.obj.obj (op ⊤)) :=
    SheafOfModules.evaluation _ (op ⊤)
  have he : E.map e.hom (pullbackSection (𝟙 X) F (evalForm (i ≫ modRed red) q)) =
      evalForm i (GradedRingHom.gradedAddHom (polyRed red) d q) :=
    fibreTwistIso_evalForm red hred hc q
  have hzero : pullbackSection (𝟙 X) F 0 = 0 :=
    (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app F).val.app (op ⊤)).hom.map_zero
  have hezero : E.map e.hom (pullbackSection (𝟙 X) F 0) = 0 :=
    (congrArg (fun z => E.map e.hom z) hzero).trans (E.map e.hom).hom.map_zero
  have hinj : Function.Injective (E.map e.hom) :=
    (ConcreteCategory.bijective_of_isIso (E.mapIso e).hom).injective
  have hinj' : Function.Injective (pullbackSection (𝟙 X) F) :=
    (show Function.LeftInverse (fun z => ((Scheme.Modules.pullbackId X).hom.app F).val.app (op ⊤) z)
      (pullbackSection (𝟙 X) F) from pullbackId_hom_pullbackSection X F).injective
  constructor
  · intro h
    rw [← he, h]
    exact hezero
  · intro h
    apply hinj'
    apply hinj
    exact (he.trans h).trans hezero.symm

/-- Reduction of a projective hypersurface along a surjective coefficient map
is the hypersurface of the reduced form, in a Cartesian square over Proj. -/
theorem projectiveHypersurface_pullback_of_surjective {A K : Type} [CommRing A] [CommRing K]
    (red : A →+* K) (hred : Function.Surjective red) {d : ℕ} (q : grading A d) :
    let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
    ∃ g : projectiveHypersurface q₀ ⟶ projectiveHypersurface q,
      IsPullback (projectiveHypersurfaceι q₀) g (modRed red) (projectiveHypersurfaceι q) := by
  let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
  let i₀ := projectiveHypersurfaceι q₀
  let i := projectiveHypersurfaceι q
  let r := modRed red
  have fac {X : Scheme} (f : X ⟶ polynomialP3 (.of K)) :
      (∃ h : X ⟶ projectiveHypersurface q, h ≫ i = f ≫ r) ↔
        (∃ h : X ⟶ projectiveHypersurface q₀, h ≫ i₀ = f) :=
    (evalForm_eq_zero_iff_factors_through_hypersurface q (f ≫ r)).symm.trans
      ((evalForm_comp_red_eq_zero_iff red hred f q).trans
        (evalForm_eq_zero_iff_factors_through_hypersurface q₀ f))
  obtain ⟨g, hg⟩ := (fac i₀).mpr ⟨𝟙 _, Category.id_comp _⟩
  refine ⟨g, IsPullback.of_isLimit (c := PullbackCone.mk i₀ g hg.symm) ?_⟩
  choose lift hlift using fun c : PullbackCone r i =>
    (fac c.fst).mp ⟨c.snd, c.condition.symm⟩
  have hlift' (c : PullbackCone r i) : lift c ≫ g = c.snd := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hg, ← Category.assoc, hlift, c.condition]
  exact PullbackCone.IsLimit.mk hg.symm lift hlift hlift'
    (fun c m hm _ => (cancel_mono i₀).mp (hm.trans (hlift c).symm))

/-- The projective hypersurface of the reduced form is also the Cartesian
base change of the original hypersurface over the coefficient spectrum. -/
theorem projectiveHypersurface_baseChange_of_surjective {A K : Type} [CommRing A] [CommRing K]
    (red : A →+* K) (hred : Function.Surjective red) {d : ℕ} (q : grading A d) :
    let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
    ∃ g : projectiveHypersurface q₀ ⟶ projectiveHypersurface q,
      IsPullback g (projectiveHypersurfaceι q₀ ≫ projModelToSpec K 3)
        (projectiveHypersurfaceι q ≫ projModelToSpec A 3) (Spec.map (CommRingCat.ofHom red)) := by
  obtain ⟨g, h⟩ := projectiveHypersurface_pullback_of_surjective red hred q
  exact ⟨g, h.flip.paste_vert (isPullback_projModelToSpec A K 3 red).flip⟩

#print axioms projectiveHypersurface_baseChange_of_surjective

end HartshorneC
