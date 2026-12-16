module

public import HartshorneC.OddPairEquations
import Mathlib.Tactic.FinCases

/-! The two-point evaluation rank bounds the actual incidence fibre. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini Stacks.LinearSubspace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (D : FamilyDivisors.{0,0}) {P : Scheme}

theorem pair_bound_of_rank [IsAlgClosed D.k] (p : P ⟶ Spec (.of D.k))
    [LocallyOfFiniteType p] (u v : P ⟶ D.X)
    (hu : u ≫ D.toBase = p) (hv : v ≫ D.toBase = p)
    (t : P) (ht : IsClosed ({t} : Set P))
    (E : EvalChart D (u t)) (G : EvalChart D (v t))
    (hr : Function.Surjective (coeffMap (fun i => ![E.row i,G.row i]))) :
    topologicalKrullDim ((pairToBase D u v).fiber t) ≤
      ((Nat.card D.basisIndex - 2 : ℕ) : WithBot ℕ∞) := by
  let γ := ((Scheme.ΓSpecIso (.of D.k)).inv ≫ p.appTop ≫ P.Γevaluation t).hom
  let : Algebra D.k (P.residueField t) := γ.toAlgebra
  have hγ : Function.Surjective γ :=
    (bijective_algebraMap_residueField_of_isClosed p t ht).2
  let b (j : Fin 2) (i : D.basisIndex) := baseValue (D := D) p (![E.row i,G.row i] j)
  refine pair_fibre_bound D u v t b (surjective_coeffMap_map γ hγ _ hr) ?_
  intro y hy j
  let w := (pairIdeal D u v).subschemeι y
  have hm : w ∈ ((pairIdeal D u v).support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y,rfl⟩
  rw [pairIdeal, Scheme.IdealSheafData.support_sup, Closeds.coe_inf,
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at hm
  fin_cases j
  · exact E.vanish u p hu w hy hm.1
  · exact G.vanish v p hv w hy hm.2

#print axioms pair_bound_of_rank
end HartshorneC.OddSplit
