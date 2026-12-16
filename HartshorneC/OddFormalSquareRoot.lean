module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Square roots of formal power series

A prescribed constant root extends uniquely when twice that root is a unit.
-/

@[expose] public noncomputable section

namespace HartshorneC.OddLegendre

open PowerSeries

variable {R : Type*} [CommRing R]

private def sqrtCoeff (q : PowerSeries R) (b : R) (d : Rˣ) : (n : ℕ) → R
  | 0 => b
  | 1 => ↑d⁻¹ * coeff 1 q
  | n + 2 => ↑d⁻¹ * (coeff (n + 2) q -
      ∑ ij ∈ (Finset.antidiagonal n).attach,
        sqrtCoeff q b d (ij.val.1 + 1) * sqrtCoeff q b d (ij.val.2 + 1))
termination_by n => n
decreasing_by
  all_goals
    have hij := Finset.mem_antidiagonal.mp ij.property
    omega

private theorem coeff_sq_one (s : PowerSeries R) :
    coeff 1 (s ^ 2) = (2 * constantCoeff s) * coeff 1 s := by
  rw [pow_two, coeff_one_mul]
  ring

private theorem coeff_sq_add_two (s : PowerSeries R) (n : ℕ) :
    coeff (n + 2) (s ^ 2) = (2 * constantCoeff s) * coeff (n + 2) s +
      ∑ ij ∈ Finset.antidiagonal n, coeff (ij.1 + 1) s * coeff (ij.2 + 1) s := by
  rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_succ_succ', Finset.sum_cons, Finset.sum_cons,
    Finset.sum_map, coeff_zero_eq_constantCoeff_apply]
  dsimp
  ring

/-- Two formal square roots with the same constant coefficient coincide when
twice that coefficient is a unit. -/
theorem eq_of_sq_eq_of_constantCoeff_eq {s t : PowerSeries R}
    (hs : IsUnit (2 * constantCoeff s)) (hc : constantCoeff s = constantCoeff t)
    (h : s ^ 2 = t ^ 2) : s = t := by
  have hu : IsUnit (s + t) := isUnit_iff_constantCoeff.mpr (by rw [map_add, ← hc, ← two_mul]; exact hs)
  have hz : (s - t) * (s + t) = 0 := by rw [sub_mul, mul_add, mul_add, ← pow_two, ← pow_two, h]; ring
  exact sub_eq_zero.mp (hu.mul_right_cancel (by simpa using hz))

/-- The constant term determines a unique formal square root when twice it is a
unit. The construction solves the coefficient equations in increasing order. -/
theorem existsUnique_square_root (q : PowerSeries R) (b : R)
    (hb : b ^ 2 = constantCoeff q) (h₂b : IsUnit (2 * b)) :
    ∃! y : PowerSeries R, y.constantCoeff = b ∧ y ^ 2 = q := by
  obtain ⟨d, hd⟩ := h₂b
  let y := PowerSeries.mk (sqrtCoeff q b d)
  have hy₀ : y.constantCoeff = b := by simp [y, sqrtCoeff]
  have hy : y ^ 2 = q := by
    apply PowerSeries.ext
    intro n
    match n with
    | 0 => simp [coeff_zero_eq_constantCoeff_apply, hy₀, hb]
    | 1 =>
      rw [coeff_sq_one, hy₀, ← hd]
      simp [y, sqrtCoeff, ← mul_assoc]
    | n + 2 =>
      rw [coeff_sq_add_two, hy₀, ← hd, ← Finset.sum_attach]
      simp only [y, coeff_mk]
      nth_rw 1 [sqrtCoeff]
      rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  exact ⟨y, ⟨hy₀, hy⟩, fun s hs =>
    eq_of_sq_eq_of_constantCoeff_eq (by rw [hs.1, ← hd]; exact d.isUnit)
      (hs.1.trans hy₀.symm) (hs.2.trans hy.symm)⟩

#print axioms existsUnique_square_root

end HartshorneC.OddLegendre
