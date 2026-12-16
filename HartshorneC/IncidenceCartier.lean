module

public import HartshorneC.IncidenceCartierLocal
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Sum

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

theorem smooth_lineModelToSpec (k : Type) [Field k] :
    SmoothOfRelativeDimension 1 (projModelToSpec k 1) := by
  have h : Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 1 =
      projModelToSpec k 1 := by
    rw [Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff, projModelToSpec_eq,
      polyDegreeZeroHom_eq_ofHom_algebraMap, Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap]
  rw [← h]
  exact Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 1

theorem isEffectiveCartierDivisor_finset_prod {X : Scheme} {α : Type}
    (I : α → X.IdealSheafData) (s : Finset α)
    (hI : ∀ a ∈ s, IsEffectiveCartierDivisor (I a)) :
    IsEffectiveCartierDivisor (∏ a ∈ s, I a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      change IsEffectiveCartierDivisor (⊤ : X.IdealSheafData)
      refine isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun x => ?_
      obtain ⟨U, hx⟩ := exists_affineOpens_mem x
      exact ⟨U.val, U.property, hx, 1, isRegular_one, by simp⟩
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isEffectiveCartierDivisor_mul _ _
        (hI _ (Finset.mem_insert_self _ _)) (ih fun b hb => hI b (Finset.mem_insert_of_mem hb))

namespace LabelledSurface

open Configuration

variable {p d : ℕ} {k : Type} [Field k] {ι : ZMod p →+* k} {D : Configuration ι}
  {q : grading k d} (F : LabelledSurface D q)

theorem line_smoothOfRelativeDimension (a : LineLabel p) :
    SmoothOfRelativeDimension 1 (F.line a ≫ surfaceMap q) := by
  rw [surfaceMap, ← Category.assoc, F.hom a, LineFrame.UnitMinor.embedding_structure]
  exact smooth_lineModelToSpec k

/-- Every marked line is an effective Cartier divisor on the constructed
smooth surface. -/
theorem line_cartier (a : LineLabel p) : IsEffectiveCartierDivisor (F.line a).ker := by
  have := F.surface.smooth
  have := F.closed a
  have := F.line_smoothOfRelativeDimension a
  exact isEffectiveCartierDivisor_of_smooth_curve_closedImmersion (surfaceMap q) (F.line a)

/-- The divisor cut out by the product of the left-hand line ideals is Cartier. -/
theorem leftIdeal_cartier [NeZero p] : IsEffectiveCartierDivisor F.leftIdeal :=
  isEffectiveCartierDivisor_finset_prod _ Finset.univ fun a _ => F.line_cartier (.inl a)

/-- The divisor cut out by the product of the right-hand line ideals is Cartier. -/
theorem rightIdeal_cartier [NeZero p] : IsEffectiveCartierDivisor F.rightIdeal :=
  isEffectiveCartierDivisor_finset_prod _ Finset.univ fun a _ => F.line_cartier (.inr a)

end LabelledSurface
end HartshorneC
