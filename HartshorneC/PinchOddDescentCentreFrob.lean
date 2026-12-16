module

public import HartshorneC.PinchOddDescentCentre
public import HartshorneC.PinchOddDescentFrobenius
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpaceOfModule
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjBaseChange

namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false

private theorem centre_mem_iff {k : Type} [Field k]
    (z : projectiveSpaceOfModule k (Fin 4 → k)) :
    z ∈ linearSubspace k _ (shearCenterForms k) ↔
      Pi.single (2 : Fin 4) 1 ∈ pointSubmodule k _ z ∧
        Pi.single (3 : Fin 4) 1 ∈ pointSubmodule k _ z := by
  rw [mem_linearSubspace_iff, shearCenterForms, Submodule.span_le, Set.range_subset_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h₂, h₃⟩ a
    fin_cases a
    · exact h₂
    · exact h₃

private theorem shearModuleIso_eq {k : Type} [Field k] :
    (shearModuleIso k).hom = (projectiveModelIso (.of k)).hom ≫
      (projectiveSpaceOfModuleIsoProjMvPolynomial (coordinateBasis k 3)).inv := by
  simp only [shearModuleIso, spaceIso, Iso.trans_hom, Iso.symm_hom,
    projectiveSpaceOfModuleIso_coordinateBasis_inv, Category.assoc, Iso.inv_hom_id_assoc]

private theorem coordinateForm_mem_iff {k : Type} [Field k] (z : P3 (.of k)) (a : Fin 4) :
    Pi.single a 1 ∈ pointSubmodule k _ ((shearModuleIso k).hom z) ↔
      MvPolynomial.X a ∈ ((projectiveModelIso (.of k)).hom z).asHomogeneousIdeal := by
  rw [mem_pointSubmodule_iff]
  apply not_iff_not.mp
  rw [← Proj.mem_basicOpen, ← Proj.mem_basicOpen]
  have he := shearModuleIso_eq (k := k)
  rw [he, Scheme.Hom.comp_apply]
  set z' := (projectiveModelIso (.of k)).hom z
  change (z' ∈ (projectiveSpaceOfModuleIsoProjMvPolynomial (coordinateBasis k 3)).inv ⁻¹ᵁ
    Proj.basicOpen _ (SymmetricAlgebra.ι k _ (Pi.single a 1))) ↔ _
  rw [projectiveSpaceOfModuleIsoProjMvPolynomial_inv_coordinateBasis k 3, Proj.map_preimage_basicOpen]
  have hb : (coordinateBasis k 3) a = Pi.single a 1 := by funext b; simp [Pi.basisFun_apply]
  rw [← hb]
  simp only [SymPow.gradedMvPolynomialHom_apply, SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- Every coefficient automorphism fixes the standard shear centre. -/
theorem shear_center_coefficient_invariant {k : Type} [Field k]
    (f : CommRingCat.of k ≅ CommRingCat.of k) (z : P3 (.of k)) :
    (shearModuleIso k).hom (pointAction (ambientIso f) z) ∈
        linearSubspace k _ (shearCenterForms k) ↔
      (shearModuleIso k).hom z ∈ linearSubspace k _ (shearCenterForms k) := by
  simp only [centre_mem_iff, coordinateForm_mem_iff]
  have he (a : Fin 4) :
      MvPolynomial.X a ∈
        ((projectiveModelIso (.of k)).hom (pointAction (ambientIso f) z)).asHomogeneousIdeal ↔
      MvPolynomial.X a ∈ ((projectiveModelIso (.of k)).hom z).asHomogeneousIdeal := by
    change MvPolynomial.X a ∈
      ((ambientMap f.inv ≫ (projectiveModelIso (.of k)).hom) z).asHomogeneousIdeal ↔ _
    rw [projectiveModelIso_hom_naturality, Scheme.Hom.comp_apply]
    apply not_iff_not.mp
    rw [← Proj.mem_basicOpen, ← Proj.mem_basicOpen]
    change ((projectiveModelIso (.of k)).hom z ∈ projModelMap 3 f.inv.hom ⁻¹ᵁ
      Proj.basicOpen _ (MvPolynomial.X a)) ↔ _
    rw [projModelMap, Proj.map_preimage_basicOpen]
    change MvPolynomial.map f.inv.hom (MvPolynomial.X a) ∉ _ ↔ _
    rw [MvPolynomial.map_X]
    exact (Proj.mem_basicOpen _ _ _).symm
  exact and_congr (he 2) (he 3)

/-- All geometric Frobenius conjugates remain off the same centre. -/
theorem shear_center_frobenius_iterate_invariant (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] [CharP k p] [PerfectRing k p] (n : ℕ) (z : P3 (.of k)) :
    (shearModuleIso k).hom ((pointAction (phi p k))^[n] z) ∈
        linearSubspace k _ (shearCenterForms k) ↔
      (shearModuleIso k).hom z ∈ linearSubspace k _ (shearCenterForms k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (shear_center_coefficient_invariant (frobeniusEquiv k p).toCommRingCatIso _).trans ih

/-- The nonzero pivot condition at a geometric point is precisely
avoidance of the standard centre. -/
theorem shear_pivot_of_notMem_center
    {k : Type} [Field k] (f : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0)
    (h : linearFunctionalPoint k _ f hf ∉ linearSubspace k _ (shearCenterForms k)) :
    shearCoord k f 2 ≠ 0 ∨ shearCoord k f 3 ≠ 0 := by
  rw [centre_mem_iff, mem_pointSubmodule_iff, mem_pointSubmodule_iff,
    linearFunctionalPoint_ι_mem, linearFunctionalPoint_ι_mem, not_and_or] at h
  exact h

#print axioms shear_center_frobenius_iterate_invariant

end HartshorneC.OddGrid
