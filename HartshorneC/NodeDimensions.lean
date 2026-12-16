module

public import HartshorneC.BranchSquares
public import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.UnitHom
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Module

namespace HartshorneC.BranchSheaf

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {A B M W : X.Modules} {a : A ⟶ M} {b : B ⟶ M} [Mono a] [Mono b]
    {ι : Type u} [Fintype ι] (point : ι → X) (frames : ∀ i, FramedNode f a b (point i))
    (hoff : ∀ p : X, (¬ ∃ i, point i = p) →
      IsIso ((stalkFunctor X p).map a) ∨ IsIso ((stalkFunctor X p).map b))

theorem linearOverBase_eq_baseLinear (f : X ⟶ Spec (.of k)) :
    Scheme.Modules.linearOverBase f = baseLinear f :=
  congrArg (fun φ => Scheme.linearOfRingHom.{u, u} X k φ)
    (congrArg (fun m => CommRingCat.Hom.hom m)
      (congrArg (fun m => (Scheme.ΓSpecIso (.of k)).inv ≫ m)
        (Scheme.Hom.appLE_eq_app f (U := ⊤))))

include frames hoff in
/-- The projective-duality comparison uses the derived H⁰ of the node
module. Restriction to its finitely many rational points bounds it. -/
theorem cohomologyZero_node_bounds :
    FiniteDimensional k (cohomologyOverField k f (node a b) 0) ∧
    finrank k (cohomologyOverField k f (node a b) 0) ≤ finrank k (ι → k) := by
  let := baseLinear f
  let E : (schemeUnit X ⟶ node a b) ≃ₗ[k] cohomologyOverField k f (node a b) 0 :=
    by
      have e := unitHomLinearEquivCohomologyOverFieldZero f (node a b)
      rw [linearOverBase_eq_baseLinear] at e
      exact e
  let e := fun i => unitStalkFrame X (point i)
  let L := (nodeSectionEvaluation point frames e).comp E.symm.toLinearMap
  have hi : Function.Injective L :=
    (nodeSectionEvaluation_injective point frames e hoff).comp E.symm.injective
  exact ⟨FiniteDimensional.of_injective L hi, LinearMap.finrank_le_finrank_of_injective hi⟩

include frames hoff in
theorem node_bounds_of_ext_equiv
    : letI := baseLinear f
      (Ext.{u} (node a b) W 2 ≃ₗ[k] (cohomologyOverField k f (node a b) 0 →ₗ[k] k)) →
      FiniteDimensional k (Ext.{u} (node a b) W 2) ∧
      finrank k (Ext.{u} (node a b) W 2) ≤ finrank k (ι → k) := by
  let := baseLinear f
  intro E
  obtain ⟨hf, hd⟩ := cohomologyZero_node_bounds point frames hoff
  refine ⟨FiniteDimensional.of_injective E.toLinearMap E.injective, ?_⟩
  rw [E.finrank_eq]
  exact (Subspace.dual_finrank_eq (K := k) (V := cohomologyOverField k f (node a b) 0)).le.trans hd

end HartshorneC.BranchSheaf
