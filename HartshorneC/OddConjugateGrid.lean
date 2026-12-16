module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Tactic.Linarith

/-! Simultaneous avoidance of Frobenius incidence equations on finite grids. -/

public section
open MvPolynomial Finset Fintype
open scoped NNRat
namespace HartshorneC.OddGrid

variable {k : Type} [Field k] {d : ℕ}

theorem grid_nonzero (S : Finset k) (P : MvPolynomial (Fin d) k)
    (hP : P ≠ 0) (h : P.totalDegree < S.card) :
    ∃ x : Fin d → k, (∀ i, x i ∈ S) ∧ eval x P ≠ 0 := by
  classical
  by_contra! hbad
  have hh := schwartz_zippel_totalDegree hP S
  have he : (piFinset fun _ : Fin d => S).filter (fun x => eval x P = 0) =
      piFinset fun _ : Fin d => S :=
    filter_true_of_mem (fun x hx => hbad x (mem_piFinset.mp hx))
  rw [he, card_piFinset] at hh
  have hc : (0 : ℚ≥0) < S.card := by exact_mod_cast (Nat.zero_le _).trans_lt h
  simp only [prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, div_self (pow_ne_zero d hc.ne')] at hh
  exact (not_lt.mpr hh) ((div_lt_iff₀ hc).mpr (by rw [one_mul]; exact_mod_cast h))

theorem geometric_bound (p : ℕ) (hp : 2 ≤ p) (m : ℕ) :
    ∑ i ∈ range (m+1), p ^ i ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have := Nat.mul_le_mul_left (p ^ m) hp
    omega

/-- For an even extension degree 2m, constraints at distances 1 through m
suffice. The i-th polynomial is indexed by i-1. -/
theorem simultaneous_avoidance (p m B : ℕ) (hp : 2 ≤ p) (hm : 5 * B < p ^ m)
    (S : Finset k) (hS : S.card = p ^ (2 * m))
    (D : MvPolynomial (Fin d) k) (P : ℕ → MvPolynomial (Fin d) k)
    (hD : D ≠ 0) (hd : D.totalDegree ≤ B)
    (hne : ∀ i < m, P i ≠ 0)
    (hdeg : ∀ i < m, (P i).totalDegree ≤ B * (1 + p ^ (i+1))) :
    ∃ x : Fin d → k, (∀ j, x j ∈ S) ∧ eval x D ≠ 0 ∧ ∀ i < m, eval x (P i) ≠ 0 := by
  classical
  have hp0 : 0 < p := by omega
  have hsum : ∑ i ∈ range m, p ^ (i+1) ≤ 2 * p ^ m := by
    have := geometric_bound p hp m
    rw [sum_range_succ'] at this
    omega
  have hprod := totalDegree_finsetProd (range m) P
  have hb : (∏ i ∈ range m, P i).totalDegree ≤ (2 * B) * (2 * p ^ m) := by
    apply hprod.trans
    refine le_trans (b := ∑ i ∈ range m, 2 * B * p ^ (i+1)) ?_ ?_
    · apply sum_le_sum
      intro i hi
      apply (hdeg i (mem_range.mp hi)).trans
      rw [mul_comm 2 B, mul_assoc]
      exact Nat.mul_le_mul_left _ (by have : 0 < p ^ (i+1) := Nat.pow_pos hp0; omega)
    · rw [← mul_sum]
      exact Nat.mul_le_mul_left _ hsum
  have htot : (D * ∏ i ∈ range m, P i).totalDegree < S.card := by
    rw [hS, two_mul, pow_add]
    apply lt_of_le_of_lt (totalDegree_mul _ _)
    apply lt_of_le_of_lt (b := 5 * B * p ^ m)
    · have hB := Nat.mul_le_mul_left B (show 1 ≤ p ^ m from Nat.pow_pos hp0)
      nlinarith
    · exact Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos hp0)
  obtain ⟨x, hx, h⟩ := grid_nonzero S _ (mul_ne_zero hD
    (Finset.prod_ne_zero_iff.mpr fun i hi => hne i (mem_range.mp hi))) htot
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at h
  exact ⟨x, hx, h.1, fun i hi => h.2 i (mem_range.mpr hi)⟩

#print axioms simultaneous_avoidance
end HartshorneC.OddGrid
