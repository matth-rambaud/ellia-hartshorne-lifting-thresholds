module

public import HartshorneC.DivisorOddDerivativeFamily
public import HartshorneC.DivisorOddDerivativeRankUnramified
public import HartshorneC.OddPencilRatio

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Hom TopologicalSpace IsLocalRing
open Stacks.Ample Stacks.InvertibleStalk Stacks.ImmersionEvaluationSurjective
open Stacks.Bertini Stacks.ProjectiveFromSections Stacks.Divisors Stacks.RelativeDifferentialStalkMap Opposite

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem span_singleton_eq_maximalIdeal_of_unit_derivative
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A]
    (D : Derivation R A A) {a u : A} (ha : a ∈ maximalIdeal A)
    (hu : Ideal.span {u} = maximalIdeal A) (hD : IsUnit (D a)) :
    Ideal.span {a} = maximalIdeal A := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hu.symm ▸ ha)
  have hum : u ∈ maximalIdeal A := hu ▸ Ideal.subset_span (Set.mem_singleton u)
  have hbunit : IsUnit b := by
    by_contra hb'
    have hbm : b ∈ maximalIdeal A := mem_nonunits_iff.mpr hb'
    apply (mem_nonunits_iff.mp
      (show D a ∈ maximalIdeal A by
        rw [hb, D.leibniz]
        exact (maximalIdeal A).add_mem ((maximalIdeal A).mul_mem_right _ hum)
          ((maximalIdeal A).mul_mem_right _ hbm))) hD
  rw [← hu]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, hu]
    exact ha
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨e, rfl⟩ := hbunit
    refine ⟨↑e⁻¹, ?_⟩
    rw [hb, mul_assoc]
    simp

/-- A function with nonvanishing differential gives a parameter on a smooth curve,
after subtracting its value at the closed point. -/
theorem span_centered_germ_eq_maximalIdeal_of_nonvanishing_derivative
    {k : Type} [Field k] [IsAlgClosed k] {Y : Scheme} (q : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 q] (y : Y) (hy : IsClosed ({y} : Set Y))
    (b : Γ(Y, ⊤))
    (hb : y ∈ nonvanishingLocus (relativeDifferentials q)
      ((universalRelativeDerivation q).d (X := op ⊤) b)) :
    ∃ c : k, Ideal.span {(Y.presheaf.Γgerm y).hom b - baseGerm q y c} =
      maximalIdeal (Y.presheaf.stalk y) := by
  classical
  let A := Y.presheaf.stalk y
  let R := (Spec (.of k)).presheaf.stalk (q y)
  let : Algebra R A := (q.stalkMap y).hom.toAlgebra
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsRegularLocalRing A := isRegularLocalRing_stalk_of_smooth_over_field q y
  have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
  have hdim := smooth_local_dimension 1 q y
  rw [topologicalKrullDimAt_eq_krullDimOfRing_stalk k Y q y hy] at hdim
  have hprincipal : (maximalIdeal A).spanFinrank = 1 := by
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact_mod_cast hreg.trans hdim
  obtain ⟨⟨u, hu⟩⟩ := ((maximalIdeal A).spanFinrank_eq_one_iff.mp hprincipal).1
  let : IsInvertibleModule Y (relativeDifferentials q) := by
    let := q.isFiniteLocallyFreeOfRank_one_relativeDifferentials
    exact isInvertibleModule_of_isFiniteLocallyFreeOfRank_one _
  obtain ⟨U, hU, v, hv⟩ := exists_germ_isStalkBasis (relativeDifferentials q) y
  let E : (relativeDifferentials q).presheaf.stalk y ≃ₗ[A] Ω[A⁄R] :=
    relativeDifferentialsStalkKaehlerEquiv q y
  let T : Ω[A⁄R] ≃ₗ[A] A := E.symm.trans hv.coord
  let d : Derivation R A A := T.toLinearMap.compDer (KaehlerDifferential.D R A)
  have hunit : IsUnit (d ((Y.presheaf.Γgerm y).hom b)) := by
    have hg := relativeDifferentialsStalkKaehlerEquiv_germ_d q y
      (OrderDual.toDual (⟨⊤, trivial⟩ : OpenNhds y)) b
    change E (((relativeDifferentials q).presheaf.Γgerm y).hom
      ((universalRelativeDerivation q).d (X := op ⊤) b)) =
        KaehlerDifferential.D R A ((Y.presheaf.Γgerm y).hom b) at hg
    change IsUnit (hv.coord (E.symm (KaehlerDifferential.D R A ((Y.presheaf.Γgerm y).hom b))))
    rw [← hg, E.symm_apply_apply]
    rw [mem_nonvanishingLocus_iff] at hb
    by_contra hn
    apply hb
    let m := ((relativeDifferentials q).presheaf.Γgerm y).hom
      ((universalRelativeDerivation q).d (X := op ⊤) b)
    have h : hv.coord m ∈ maximalIdeal A := mem_nonunits_iff.mpr hn
    change m ∈ Stacks.ModuleStalk.maximalSmul (relativeDifferentials q) y
    rw [← hv.smul_coord m]
    exact Submodule.smul_mem_smul h (Submodule.mem_top)
  let : Algebra k A := (baseGerm q y).toAlgebra
  obtain ⟨c, hc⟩ := (bijective_algebraMap_residueField_of_isClosed q y hy).surjective
    (residue A ((Y.presheaf.Γgerm y).hom b))
  have hcm : (Y.presheaf.Γgerm y).hom b - baseGerm q y c ∈ maximalIdeal A := by
    rw [← ker_residue, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hc.symm
  have hdc : d (baseGerm q y c) = 0 := by
    let r : R := ((Spec (.of k)).presheaf.Γgerm (q y)).hom ((Scheme.ΓSpecIso (.of k)).inv c)
    have hcr : algebraMap R A r = baseGerm q y c :=
      q.germ_stalkMap_apply ⊤ y trivial _
    rw [← hcr, Derivation.map_algebraMap]
  refine ⟨c, span_singleton_eq_maximalIdeal_of_unit_derivative d hcm hu.symm ?_⟩
  rwa [map_sub, hdc, sub_zero]

#print axioms span_centered_germ_eq_maximalIdeal_of_nonvanishing_derivative

end HartshorneC
