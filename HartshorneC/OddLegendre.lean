module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Legendre coefficient in odd characteristic

For an odd prime `p`, put `m = (p - 1) / 2`. The coefficient of `X^(p-1)`
in the `m`th power of a Legendre cubic vanishes for some nonsingular parameter
in every algebraically closed field of characteristic `p`. The vanishing
persists after any translation of the variable.
-/

@[expose] public noncomputable section

open Polynomial
open scoped Polynomial

namespace HartshorneC.OddLegendre

variable {k : Type*}

section Ring

variable [CommRing k]

/-- The cubic on the right-hand side of the Legendre equation. -/
def cubic (param : k) : k[X] := X * (X - 1) * (X - C param)

/-- The polynomial whose value at `param` is the coefficient of `X^(2*m)` in
`cubic param ^ m`. -/
def hasse (k : Type*) [CommRing k] (m : ℕ) : k[X] :=
  C ((-1 : k) ^ m) * ∑ i ∈ Finset.range (m + 1), monomial i ((m.choose i : k) ^ 2)

private theorem coeff_X_sub_C_pow (a : k) (m i : ℕ) :
    ((X - C a) ^ m).coeff i = (-a) ^ (m - i) * (m.choose i : k) := by
  rw [sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow]

/-- Coefficient calculation by the binomial theorem and symmetry of `Nat.choose`. -/
theorem coeff_cubic_pow (m : ℕ) (param : k) :
    (cubic param ^ m).coeff (m + m) = (hasse k m).eval param := by
  rw [cubic, mul_pow, mul_pow, mul_assoc, coeff_X_pow_mul, hasse, eval_mul, eval_C,
    eval_finsetSum, Finset.mul_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by simpa using hi
  simp only [← C_1, coeff_X_sub_C_pow, eval_monomial, Nat.sub_sub_self him,
    Nat.choose_symm him, neg_eq_neg_one_mul param, mul_pow]
  calc
    _ = ((-1 : k) ^ (m - i) * (-1) ^ i) * ((m.choose i : k) ^ 2 * param ^ i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel him]

/-- Every coefficient within the indicated finite sum is the signed square
of the corresponding binomial coefficient. -/
theorem coeff_hasse (m i : ℕ) (hi : i ≤ m) :
    (hasse k m).coeff i = (-1 : k) ^ m * (m.choose i : k) ^ 2 := by
  rw [hasse, coeff_C_mul, finsetSum_coeff, Finset.sum_eq_single i, coeff_monomial_same]
  · intro j _ hji
    exact coeff_monomial_of_ne _ hji.symm
  · simp [hi]

@[simp] theorem eval_zero_hasse (m : ℕ) : (hasse k m).eval 0 = (-1 : k) ^ m := by
  rw [← taylor_coeff_zero, taylor_zero, coeff_hasse m 0 (Nat.zero_le m)]
  simp

end Ring

section Field

variable [Field k]

private theorem degree_hasse_ne_zero (m : ℕ) (hm : 0 < m) : (hasse k m).degree ≠ 0 := by
  have hcoeff : (hasse k m).coeff m ≠ 0 := by simp [coeff_hasse]
  have hdeg := le_degree_of_ne_zero hcoeff
  intro hzero
  rw [hzero] at hdeg
  exact (not_le_of_gt (WithBot.coe_pos.mpr hm)) hdeg

private theorem eval_one_hasse_ne_zero (p m : ℕ) (hp : p.Prime) [CharP k p]
    (hpm : p = m + m + 1) : (hasse k m).eval 1 ≠ 0 := by
  rw [← coeff_cubic_pow, cubic, C_1, mul_assoc, ← pow_two, mul_pow, ← pow_mul,
    coeff_X_pow_mul, ← C_1, coeff_X_sub_C_pow]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  rw [Ne, CharP.cast_eq_zero_iff k p]
  intro hdvd
  have hcop := hp.coprime_choose_of_lt (by omega : 2 * m < p) (by omega : m ≤ 2 * m)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)

/-- A root of the Legendre coefficient polynomial has parameter different from
both `0` and `1`. -/
theorem exists_coeff_cubic_pow_eq_zero [IsAlgClosed k] (p : ℕ) (hp : p.Prime)
    (hp₂ : p ≠ 2) [CharP k p] :
    ∃ param : k, param ≠ 0 ∧ param ≠ 1 ∧ (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  let m := (p - 1) / 2
  have hmod := hp.mod_two_eq_one_iff_ne_two.mpr hp₂
  have hpge := hp.two_le
  have hpm : p = m + m + 1 := by dsimp [m]; omega
  have hm : 0 < m := by omega
  obtain ⟨param, hparam⟩ := IsAlgClosed.exists_root (hasse k m) (degree_hasse_ne_zero m hm)
  change (hasse k m).eval param = 0 at hparam
  refine ⟨param, ?_, ?_, ?_⟩
  · rintro rfl
    rw [eval_zero_hasse] at hparam
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hparam
  · rintro rfl
    exact eval_one_hasse_ne_zero p m hp hpm hparam
  · change (cubic param ^ m).coeff (p - 1) = 0
    rw [show p - 1 = m + m by omega, coeff_cubic_pow, hparam]

private theorem coeff_translate_power (p i : ℕ) (hp : p.Prime) [CharP k p]
    (a : k) (hi : i < 2 * p - 1) (hne : i ≠ p - 1) :
    ((X + C a) ^ i).coeff (p - 1) = 0 := by
  have hpge := hp.two_le
  by_cases hip : p ≤ i
  · let : Fact p.Prime := ⟨hp⟩
    have hsplit : (X + C a : k[X]) ^ i = (X ^ p + C (a ^ p)) * (X + C a) ^ (i - p) := by
      calc
        (X + C a : k[X]) ^ i = (X + C a) ^ (p + (i - p)) := by
          rw [Nat.add_sub_of_le hip]
        _ = _ := by rw [pow_add, add_pow_char (X : k[X]) (C a) p, map_pow]
    rw [hsplit, add_mul, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_add,
      coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega : i - p < p - 1)]
    simp
  · rw [coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega : i < p - 1)]
    simp

/-- For degree below `2*p-1`, the coefficient at `p-1` is unchanged by translating
`X` by a constant. Frobenius removes the contribution from degrees at least `p`. -/
theorem coeff_taylor_eq (p : ℕ) (hp : p.Prime) [CharP k p]
    (a : k) (q : k[X]) (hq : q.natDegree < 2 * p - 1) :
    (q.taylor a).coeff (p - 1) = q.coeff (p - 1) := by
  have hpge := hp.two_le
  calc
    (q.taylor a).coeff (p - 1) =
        ((∑ i ∈ Finset.range (2 * p - 1), monomial i (q.coeff i)).taylor a).coeff (p - 1) := by
      exact congrArg (fun r : k[X] => (r.taylor a).coeff (p - 1)) (q.as_sum_range' _ hq)
    _ = _ := by
      simp only [map_sum, taylor_monomial, finsetSum_coeff, coeff_C_mul]
      rw [Finset.sum_eq_single (p - 1)]
      · rw [coeff_X_add_C_pow, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
          mul_one]
      · intro i hi hne
        rw [coeff_translate_power p i hp a (Finset.mem_range.mp hi) hne, mul_zero]
      · simp only [Finset.mem_range]
        omega

private theorem natDegree_cubic_le (param : k) : (cubic param).natDegree ≤ 3 := by
  have h := natDegree_mul_le (p := (X : k[X])) (q := X - C 1)
  rw [natDegree_X, natDegree_X_sub_C (1 : k)] at h
  have h' := natDegree_mul_le (p := X * (X - C (1 : k))) (q := X - C param)
  rw [natDegree_X_sub_C] at h'
  rw [cubic, ← C_1]
  omega

/-- A vanishing Legendre coefficient stays zero at every translated variable. -/
theorem coeff_cubic_pow_comp_eq_zero (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) [CharP k p]
    (param a : k) (hparam : (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0) :
    ((cubic param).comp (X + C a) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  let m := (p - 1) / 2
  have hmod := hp.mod_two_eq_one_iff_ne_two.mpr hp₂
  have hpge := hp.two_le
  have hdegree : (cubic param ^ m).natDegree < 2 * p - 1 := by
    calc
      (cubic param ^ m).natDegree ≤ m * (cubic param).natDegree := natDegree_pow_le
      _ ≤ m * 3 := Nat.mul_le_mul_left m (natDegree_cubic_le param)
      _ < 2 * p - 1 := by dsimp [m]; omega
  change ((cubic param).comp (X + C a) ^ m).coeff (p - 1) = 0
  rw [← pow_comp, ← taylor_apply, coeff_taylor_eq p hp a _ hdegree]
  exact hparam

end Field

#print axioms coeff_cubic_pow
#print axioms exists_coeff_cubic_pow_eq_zero
#print axioms coeff_cubic_pow_comp_eq_zero

end HartshorneC.OddLegendre
