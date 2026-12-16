module

public import HartshorneC.OddPairRank
public import HartshorneC.OddAvoidance

/-! Simultaneous smoothness, ramification avoidance and point separation
from a dimension estimate for the locus of identified pairs. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini
open Stacks.LinearSubspace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem smooth_embedded_member_of_pair_space (D : FamilyDivisors.{0,0}) [IsAlgClosed D.k]
    [SmoothOfRelativeDimension 2 D.toBase] [IsProper D.toBase]
    [NoetherianSpace D.universalDivisorScheme]
    [LocallyOfFinitePresentation D.universalFamilyMap]
    (hgen : D.Generates) (x : D.X)
    (Z : Set D.X) (hz : Z.Finite) (hzc : ∀ z ∈ Z, IsClosed ({z} : Set D.X))
    (hr : 3 ≤ Nat.card D.basisIndex)
    (hjet : ∀ z : D.X, IsClosed ({z} : Set D.X) → z ∉ Z → Function.Surjective (D.evalVector z))
    (F : D.X ⟶ P3 (.of D.k)) (hF : F ≫ structureMap (.of D.k) = D.toBase)
    (hbranch : SheafOfModules.supp (Limits.cokernel
      (projectionDifferential F (structureMap (.of D.k)))) ⊆ Z)
    {P : Scheme} [CompactSpace P] (p : P ⟶ Spec (.of D.k)) [LocallyOfFiniteType p]
    (u v : P ⟶ D.X) (hu : u ≫ D.toBase = p) (hv : v ≫ D.toBase = p)
    (hdim : topologicalKrullDim P ≤ 1)
    (hrank : ∀ t : P, IsClosed ({t} : Set P) →
      ∃ (E : EvalChart D (u t)) (G : EvalChart D (v t)),
        Function.Surjective (coeffMap (fun i => ![E.row i,G.row i])))
    (hcover : ∀ y z : D.X, IsClosed ({y} : Set D.X) → IsClosed ({z} : Set D.X) →
      y ∉ Z → z ∉ Z → y ≠ z → F y = F z → ∃ t : P, u t = y ∧ v t = z) :
    ∃ c : Fin (Module.finrank D.k D.V) → D.k,
      let I := D.divisor (∑ i, c i • D.basis i)
      D.sectionOf (∑ i, c i • D.basis i) ≠ 0 ∧ Smooth (I.subschemeι ≫ D.toBase) ∧
        Disjoint (I.support : Set D.X) Z ∧ IsClosedImmersion (I.subschemeι ≫ F) := by
  let f := pairToBase D u v
  have : LocallyOfFiniteType f := by unfold f pairToBase; infer_instance
  have : QuasiCompact f := by unfold f pairToBase; infer_instance
  have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace p
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian (pairIdeal D u v).subscheme := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace (pairIdeal D u v).subscheme := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian (pairIdeal D u v).subscheme := ⟨⟩
  refine smooth_embedded_member D hgen x Z hz hzc hr hjet F hF hbranch
    (f ≫ p) p f rfl (pairToParameter D p u v) (pair_comm D p u v)
    (d := ((Nat.card D.basisIndex - 1 : ℕ) : WithBot ℕ∞)) ?_ ?_ ?_
  · exact_mod_cast (by omega : Nat.card D.basisIndex - 1 < Nat.card D.basisIndex)
  · intro y hy
    have hc : IsClosed ({f y} : Set P) := f.closedPoints_subset_preimage_closedPoints hy
    obtain ⟨E,G,h⟩ := hrank (f y) hc
    have hle := add_le_add (pair_bound_of_rank D p u v hu hv (f y) hc E G h)
      ((topologicalKrullDimAt_le_topologicalKrullDim (f y)).trans hdim)
    rw [← Nat.cast_one (R := WithBot ℕ∞), ← Nat.cast_add,
      show Nat.card D.basisIndex - 2 + 1 = Nat.card D.basisIndex - 1 by omega] at hle
    exact hle
  · intro c I y z hy hz' h₁ h₂ h₃ h₄ hne he
    obtain ⟨t,rfl,rfl⟩ := hcover y z hy hz' h₃ h₄ hne he
    exact pair_hits D p u v hu hv c t h₁ h₂

#print axioms smooth_embedded_member_of_pair_space
end HartshorneC.OddSplit
