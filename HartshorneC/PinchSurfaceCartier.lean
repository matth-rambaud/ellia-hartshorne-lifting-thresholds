module

public import HartshorneC.LiftedPair
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.FlatCartierFibre
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
public import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

/-- The pullback of the ideal of a closed immersion is the ideal of the
base-changed closed immersion. -/
theorem cartier_ker_eq_comap {Z₀ X₀ Z X : Scheme} {i₀ : Z₀ ⟶ X₀} {u : X₀ ⟶ X}
    {i : Z ⟶ X} {v : Z₀ ⟶ Z} [IsClosedImmersion i] (h : IsPullback i₀ v u i) :
    i₀.ker = i.ker.comap u := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i u,
    ← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

/-- A surjective field quotient of a ring represents the residue field at
the point of its spectrum that it defines. -/
private theorem exists_iso_specResidueField_of_surjective {A K : Type} [CommRing A] [Field K]
    (red : A →+* K) (hred : Function.Surjective red) :
    let r := Spec.map (CommRingCat.ofHom red)
    let s := r (IsLocalRing.closedPoint K)
    ∃ e : Spec (.of K) ≅ Spec ((Spec (.of A)).residueField s),
      e.hom ≫ (Spec (.of A)).fromSpecResidueField s = r := by
  let r := Spec.map (CommRingCat.ofHom red)
  let x : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
  have : IsClosedImmersion r := IsClosedImmersion.spec_of_surjective _ hred
  have := isIso_residueFieldMap_of_stalkMap_surjective r x
    (r.stalkMap_surjective x)
  have := isIso_fromSpecResidueField_of_field K x
  refine ⟨(asIso ((Spec (.of K)).fromSpecResidueField x)).symm ≪≫
    asIso (Spec.map (r.residueFieldMap x)), ?_⟩
  change (inv ((Spec (.of K)).fromSpecResidueField x) ≫ Spec.map (r.residueFieldMap x)) ≫
    (Spec (.of A)).fromSpecResidueField (r x) = r
  rw [Category.assoc, r.SpecMap_residueFieldMap_fromSpecResidueField, IsIso.inv_hom_id_assoc]

theorem cartier_on_allFibres_of_cartier_specialFibre {A K : Type} [CommRing A] [Field K]
    [Subsingleton ↥(Spec (.of A))] (red : A →+* K) (hred : Function.Surjective red)
    {X X₀ : Scheme} {p : X ⟶ Spec (.of A)}
    {p₀ : X₀ ⟶ Spec (.of K)} {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red)))
    (I : X.IdealSheafData) (hcartier : IsEffectiveCartierDivisor (I.comap u)) :
    ∀ z : Spec (.of A), IsEffectiveCartierDivisor (I.comap (p.fiberι z)) := by
  intro z
  let r := Spec.map (CommRingCat.ofHom red)
  let s := r (IsLocalRing.closedPoint K)
  have hz : z = s := Subsingleton.elim _ _
  subst z
  obtain ⟨e, he⟩ := exists_iso_specResidueField_of_surjective red hred
  have h' : IsPullback u (p₀ ≫ e.hom) p ((Spec (.of A)).fromSpecResidueField s) :=
    h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp)
      (by simpa using he.symm)
  change IsEffectiveCartierDivisor (I.comap (pullback.fst p _))
  have hh : IsEffectiveCartierDivisor ((I.comap (pullback.fst p _)).comap
      h'.isoPullback.hom) := by
    rw [← Scheme.IdealSheafData.comap_comp, h'.isoPullback_hom_fst]
    exact hcartier
  have hh' := isPullbackDefined_of_flat h'.isoPullback.inv _ hh
  rwa [IsPullbackDefined, ← Scheme.IdealSheafData.comap_comp,
    Iso.inv_hom_id, Scheme.IdealSheafData.comap_id] at hh'

/-- A flat closed subscheme of a flat, finitely presented scheme over a
one-point affine base is relative Cartier if it is Cartier on the special fibre. -/
theorem relativeCartier_of_flat_of_specialFibre {A K : Type} [CommRing A] [Field K]
    [Subsingleton ↥(Spec (.of A))] (red : A →+* K) (hred : Function.Surjective red)
    {X X₀ Z : Scheme} {p : X ⟶ Spec (.of A)} [Flat p] [LocallyOfFinitePresentation p]
    {p₀ : X₀ ⟶ Spec (.of K)} {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red)))
    (i : Z ⟶ X) [IsClosedImmersion i] [Flat (i ≫ p)] [LocallyOfFinitePresentation (i ≫ p)]
    (hcartier : IsEffectiveCartierDivisor (i.ker.comap u)) :
    IsRelativeEffectiveCartierDivisor p i.ker := by
  have hi : i.ker.subschemeι = inv i.toImage ≫ i := by
    apply (cancel_epi i.toImage).mp
    simp
  have hflat : Flat (i.ker.subschemeι ≫ p) := by
    rw [hi, Category.assoc]
    infer_instance
  have hfp : LocallyOfFinitePresentation (i.ker.subschemeι ≫ p) := by
    rw [hi, Category.assoc]
    infer_instance
  exact isRelativeEffectiveCartierDivisor_of_flat_of_fibres p i.ker
    (cartier_on_allFibres_of_cartier_specialFibre red hred h i.ker hcartier)

/-- The spectrum of a ring with a surjective field quotient and nilpotent
kernel elements has at most one point. -/
theorem subsingleton_spec_of_surjective_of_le_nilradical
    {A K : Type} [CommRing A] [Field K] (red : A →+* K)
    (hred : Function.Surjective red) (hker : RingHom.ker red ≤ nilradical A) :
    Subsingleton ↥(Spec (.of A)) := by
  have hr := range_comap_of_surjective K red hred
  rw [(PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr hker] at hr
  have hs : Function.Surjective (PrimeSpectrum.comap red) := Set.range_eq_univ.mp hr
  exact hs.subsingleton

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The kernel of the lifted curve on the lifted hypersurface is a relative
effective Cartier divisor whenever the special curve is Cartier. -/
theorem PairOnSurface.relativeCartier
    {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* k}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {C Y : Scheme} {i₀ : C ⟶ polynomialP3 (.of k)}
    {j : Y ⟶ polynomialP3 (.of (Trunc π n))} [IsClosedImmersion j]
    [Flat (j ≫ projModelToSpec (Trunc π n) 3)] {u : C ⟶ Y} {d : ℕ}
    {a : grading k d} {b : grading (Trunc π n) d}
    (P : PairOnSurface (truncRed ρ hr hn) i₀ j u a b) [Flat (surfaceMap b)]
    (hcartier : IsEffectiveCartierDivisor P.special.ker) :
    IsRelativeEffectiveCartierDivisor (surfaceMap b) P.total.ker := by
  let red := truncRed ρ hr hn
  have hs : Function.Surjective red := truncRed_surjective hρ hr hn
  have hnil : RingHom.ker red ≤ nilradical (Trunc π n) := by
    rw [truncRed_ker hρ hπ hr hn, Ideal.span_singleton_le_iff_mem, mem_nilradical]
    exact ⟨n, by simpa only [Algebra.algebraMap_self_apply] using
      trunc_parameter_pow_eq_zero (B := Trunc π n) π n⟩
  let := subsingleton_spec_of_surjective_of_le_nilradical red hs hnil
  have htotal : P.total ≫ surfaceMap b = j ≫ projModelToSpec (Trunc π n) 3 := by
    rw [surfaceMap, ← Category.assoc, P.total_eq]
  have : Flat (P.total ≫ surfaceMap b) := htotal.symm ▸ inferInstance
  have : LocallyOfFiniteType (surfaceMap b) := by
    unfold surfaceMap
    infer_instance
  have : LocallyOfFinitePresentation (surfaceMap b) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFiniteType (P.total ≫ surfaceMap b) := by
    rw [htotal]
    infer_instance
  have : LocallyOfFinitePresentation (P.total ≫ surfaceMap b) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact relativeCartier_of_flat_of_specialFibre red hs P.surface_cart P.total
    ((cartier_ker_eq_comap P.curve_cart.flip) ▸ hcartier)

#print axioms relativeCartier_of_flat_of_specialFibre
#print axioms PairOnSurface.relativeCartier

end HartshorneC
