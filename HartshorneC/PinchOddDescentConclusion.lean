module

public import HartshorneC.PinchOddDescentShearIncidenceFinal

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.ProjectiveSpaceOfModule
open Stacks.AlgebraicGeometry.ProjTwistChain

namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false

/-- Two closed curves off the standard centre have a proper bad shear
locus in the four-dimensional parameter space. -/
theorem exists_bad_shear_polynomial_of_disjoint_centre
    (k : Type) [Field k] [IsAlgClosed k] {C T : Scheme}
    (i : C ⟶ P3 (.of k)) (t : T ⟶ P3 (.of k)) [IsClosedImmersion i] [IsClosedImmersion t]
    (hi : Disjoint (Set.range (i ≫ (shearModuleIso k).hom))
      (linearSubspace k _ (shearCenterForms k)))
    (ht : Disjoint (Set.range (t ≫ (shearModuleIso k).hom))
      (linearSubspace k _ (shearCenterForms k))) :
    ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧ ∀ x : Fin 4 → k,
      ¬ Disjoint (Set.range i) (shearAction x '' Set.range t) → eval x Q = 0 := by
  let I := i ≫ (shearModuleIso k).hom
  let T' := t ≫ (shearModuleIso k).hom
  have hI : IsClosedImmersion I := inferInstanceAs (IsClosedImmersion (i ≫ (shearModuleIso k).hom))
  have hT : IsClosedImmersion T' := inferInstanceAs (IsClosedImmersion (t ≫ (shearModuleIso k).hom))
  obtain ⟨i', hifac, -⟩ := exists_finite_projection_off_center I (shearCenterForms k) hi
  obtain ⟨t', htfac, -⟩ := exists_finite_projection_off_center T' (shearCenterForms k) ht
  have : IsClosedImmersion (i' ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι) :=
    hifac.symm ▸ hI
  have : IsClosedImmersion (t' ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι) :=
    htfac.symm ▸ hT
  obtain ⟨Q₀, h₀, hvan₀⟩ := shear_projection_chart_bad_polynomial k i' t' 0
  obtain ⟨Q₁, h₁, hvan₁⟩ := shear_projection_chart_bad_polynomial k i' t' 1
  refine ⟨Q₀ * Q₁, mul_ne_zero h₀ h₁, fun x hx => ?_⟩
  have hcol : ¬ Disjoint (Set.range I)
      (ProjectiveSpaceOfModule.map k (Fin 4 → k) (shearForm k x) '' Set.range T') := by
    obtain ⟨z, ⟨a, ha⟩, w, ⟨b, hb⟩, hw⟩ := Set.not_disjoint_iff.mp hx
    apply Set.not_disjoint_iff.mpr
    refine ⟨(shearModuleIso k).hom z, ⟨a, congrArg (fun z => (shearModuleIso k).hom z) ha⟩,
      T' b, ⟨b, rfl⟩, ?_⟩
    change (ProjectiveSpaceOfModule.map k (Fin 4 → k) (shearForm k x))
      ((shearModuleIso k).hom (t b)) = _
    rw [← shearModuleIso_action, hb, hw]
  have havoid (g : Module.Dual k (Fin 4 → k)) (hg : g ≠ 0)
      (hm : linearFunctionalPoint k _ g hg ∈ Set.range T') :
      shearCoord k g 2 ≠ 0 ∨ shearCoord k g 3 ≠ 0 :=
    shear_pivot_of_notMem_center g hg (Set.disjoint_left.mp ht hm)
  obtain ⟨f, g, hf, hg, hfI, hgT, he, hj⟩ := exists_normalized_shear_collision
    k (Set.range I) (Set.range T') I.isClosedEmbedding.isClosed_range
    T'.isClosedEmbedding.isClosed_range havoid x hcol
  rw [← hifac] at hfI
  rw [← htfac] at hgT
  rw [_root_.map_mul]
  rcases hj with h₂ | h₃
  · rw [hvan₀ x ⟨f, g, hf, hg, hfI, hgT, he, h₂.1, h₂.2⟩, zero_mul]
  · rw [hvan₁ x ⟨f, g, hf, hg, hfI, hgT, he, h₃.1, h₃.2⟩, mul_zero]

private def frobeniusConjugate (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [CharP k p] [PerfectRing k p] {C : Scheme} (t : C ⟶ P3 (.of k)) :
    ℕ → (C ⟶ P3 (.of k)) :=
  Nat.rec t (fun _ q => q ≫ (phi p k).hom)

private theorem frobeniusConjugate_closedImmersion
    (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {C : Scheme} (t : C ⟶ P3 (.of k)) [IsClosedImmersion t] (n : ℕ) :
    IsClosedImmersion (frobeniusConjugate p t n) := by
  induction n with
  | zero => exact inferInstanceAs (IsClosedImmersion t)
  | succ n ih =>
    change IsClosedImmersion (frobeniusConjugate p t n ≫ (phi p k).hom)
    infer_instance

private theorem range_frobeniusConjugate
    (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {C : Scheme} (t : C ⟶ P3 (.of k)) (n : ℕ) :
    Set.range (frobeniusConjugate p t n) = (pointAction (phi p k))^[n] '' Set.range t := by
  induction n with
  | zero =>
    change Set.range t = _
    rw [Function.iterate_zero, Set.image_id]
  | succ n ih =>
    change Set.range (frobeniusConjugate p t n ≫ (phi p k).hom) = _
    rw [Function.iterate_succ', Set.image_comp, ← ih]
    rw [show ⇑(frobeniusConjugate p t n ≫ (phi p k).hom) =
      ⇑(pointAction (phi p k)) ∘ ⇑(frobeniusConjugate p t n) from
        funext (fun z => Scheme.Hom.comp_apply _ _ z), Set.range_comp]

/-- A Witt-obstructed geometric integral space curve gives a smooth
integral space curve over the prime field with no lift modulo `p²`. -/
theorem exists_primeField_integralCurve_no_zmod_square
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    [IsAlgClosed k] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    {T : Scheme} [IsIntegral T] (t : T ⟶ P3 (.of k)) [IsClosedImmersion t]
    [SmoothOfRelativeDimension 1 (t ≫ structureMap (.of k))]
    (hn : ¬ HasFlatEmbeddedLift t (CommRingCat.ofHom (OddLegendre.wittReduction p k))) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsIntegral C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
        ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  have hd : topologicalKrullDim T ≤ 1 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1
      (t ≫ structureMap (.of k))).le
  obtain ⟨M, hM⟩ := exists_move_disjoint_shear_center k t hd
  let t' := t ≫ (move (.of k) M).hom
  have hcl : IsClosedImmersion t' := inferInstanceAs (IsClosedImmersion (t ≫ (move (.of k) M).hom))
  have hsm : SmoothOfRelativeDimension 1 (t' ≫ structureMap (.of k)) := by
    change SmoothOfRelativeDimension 1 ((t ≫ _) ≫ _)
    rw [Category.assoc, move_base]
    infer_instance
  apply OddSplit.exists_primeField_integralCurve_no_zmod_square_of_shear p k t'
    (no_witt_lift_any_translate p k t hn M)
  intro n
  let u := frobeniusConjugate p t' n
  have hu : IsClosedImmersion u := frobeniusConjugate_closedImmersion p t' n
  have huR : Set.range u = (pointAction (phi p k))^[n] '' Set.range t' :=
    range_frobeniusConjugate p t' n
  have hR : Disjoint (Set.range (u ≫ (shearModuleIso k).hom))
      (linearSubspace k (Fin 4 → k) (shearCenterForms k)) := by
    rw [Set.disjoint_left]
    intro z hz hc
    obtain ⟨a, rfl⟩ := hz
    obtain ⟨w, ⟨b, rfl⟩, hw⟩ := huR ▸ (Set.mem_range_self a : u a ∈ Set.range u)
    change (shearModuleIso k).hom (u a) ∈ _ at hc
    rw [← hw] at hc
    exact Set.disjoint_left.mp hM ⟨b, rfl⟩
      ((shear_center_frobenius_iterate_invariant p n (t' b)).mp hc)
  simpa only [huR] using exists_bad_shear_polynomial_of_disjoint_centre k t' u hM hR

#print axioms exists_primeField_integralCurve_no_zmod_square

end HartshorneC.OddGrid
