module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public section
open Matrix Module
namespace HartshorneC.Geo
variable {K ι τ : Type} [Field K] [Finite ι] [Finite τ]

theorem matrix_full_minor (A : Matrix ι τ K) :
    ∃ (i : Fin A.rank → ι) (j : Fin A.rank → τ), (A.submatrix i j).det ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite τ
  obtain ⟨σ, a, ha, he, hi⟩ := exists_linearIndependent' K A.row
  let _ : Fintype σ := Fintype.ofInjective a ha
  have hc : Fintype.card σ = A.rank := by
    rw [← finrank_span_eq_card hi, he, A.finrank_span_range_row]
  let e := Fintype.equivOfCardEq ((Fintype.card_fin A.rank).trans hc.symm)
  let i := a ∘ e
  let B := A.submatrix i id
  have hb : B.rank = A.rank := by
    rw [← B.finrank_span_range_row, finrank_span_eq_card (show LinearIndependent K B.row from
      hi.comp e e.injective), Fintype.card_fin]
  obtain ⟨δ, b, hb', he', hi'⟩ := exists_linearIndependent' K B.col
  let _ : Fintype δ := Fintype.ofInjective b hb'
  have hc' : Fintype.card δ = A.rank := by
    rw [← finrank_span_eq_card hi', he', B.finrank_span_range_col, hb]
  let e' := Fintype.equivOfCardEq ((Fintype.card_fin A.rank).trans hc'.symm)
  let j := b ∘ e'
  refine ⟨i, j, ?_⟩
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
    Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.finrank_span_range_col]
  exact finrank_span_eq_card (show LinearIndependent K (A.submatrix i j).col from hi'.comp e' e'.injective)

theorem matrix_rank_le_iff (A : Matrix ι τ K) (r : ℕ) :
    A.rank ≤ r ↔ ∀ d : ℕ, r < d → ∀ (i : Fin d → ι) (j : Fin d → τ),
      (A.submatrix i j).det = 0 := by
  constructor
  · intro h d hd i j
    by_contra hn
    have hh := (A.rank_submatrix_le i j).trans h
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hh
    exact hd.not_ge hh
  · intro h
    obtain ⟨i,j,hij⟩ := matrix_full_minor A
    exact le_of_not_gt fun hlt => hij (h _ hlt i j)

#print axioms matrix_rank_le_iff
end HartshorneC.Geo
