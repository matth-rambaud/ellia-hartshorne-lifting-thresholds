module

public import HartshorneC.OddLegendre
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# The correction at source infinity for the Frobenius graph bundle

The missing coefficient at degree `p - 1` makes the remainder of division by
`X ^ p` have degree at most `p - 2`. Its suitably reflected polynomial is
regular in the infinity coordinate `1 / x`, so it gives an explicit formula
for the regular part of `y ^ p / x ^ p` after subtracting a polynomial in
`x` and `y`.
-/

@[expose] public noncomputable section

open Polynomial
open scoped Polynomial

namespace HartshorneC.DivisorConnection

variable {k : Type*} [Field k]

/-- The selected coefficient of the dividend passes to its remainder, since
multiplication by `X ^ p` contributes only in degrees at least `p`. -/
theorem natDegree_modByMonic_X_pow_le (f : k[X]) (p : ℕ) (hp : 2 ≤ p)
    (hf : f.coeff (p - 1) = 0) : (f %ₘ X ^ p).natDegree ≤ p - 2 := by
  have hmonic : (X ^ p : k[X]).Monic := monic_X_pow p
  have hne : (X ^ p : k[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    simp at this
    omega
  have hr : (f %ₘ X ^ p).natDegree < p := by
    simpa using natDegree_modByMonic_lt f hmonic hne
  have hc : (f %ₘ X ^ p).coeff (p - 1) = 0 := by
    have h := congrArg (fun q : k[X] => q.coeff (p - 1)) (modByMonic_add_div f (X ^ p))
    simpa [coeff_add, coeff_X_pow_mul', show ¬p ≤ p - 1 by omega, hf] using h
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hn' : n < p
  · rwa [show n = p - 1 by omega]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The polynomial part of `y ^ p / x ^ p`, after using the Legendre equation. -/
def correction (lambda : k) (p : ℕ) : k[X] :=
  OddLegendre.cubic lambda ^ ((p - 1) / 2) /ₘ X ^ p

/-- The regular coefficient of `y / x ^ 2` on the chart at infinity. -/
def infinityRemainder (lambda : k) (p : ℕ) : k[X] :=
  (OddLegendre.cubic lambda ^ ((p - 1) / 2) %ₘ X ^ p).reflect (p - 2)

/-- After subtracting the finite-chart correction, the remaining function
is the product of `v = y / x ^ 2` and a polynomial in `u = x⁻¹`. -/
theorem legendre_principal_part {K : Type*} [Field K] (i : k →+* K) (lambda : k)
    (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2)
    (hf : (OddLegendre.cubic lambda ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (x y : K) (hx : x ≠ 0) (hy : y ^ 2 = (OddLegendre.cubic lambda).eval₂ i x) :
    y ^ p / x ^ p - y * (correction lambda p).eval₂ i x =
      (y / x ^ 2) * (infinityRemainder lambda p).eval₂ i x⁻¹ := by
  let r := OddLegendre.cubic lambda ^ ((p - 1) / 2) %ₘ X ^ p
  let m := (p - 1) / 2
  have hpge := hp.two_le
  have hmod := hp.mod_two_eq_one_iff_ne_two.mpr hp₂
  have hpodd : p = 2 * m + 1 := by dsimp [m]; omega
  have hy' : y ^ p = y * ((OddLegendre.cubic lambda) ^ m).eval₂ i x := by
    rw [eval₂_pow, ← hy, ← pow_mul, ← pow_succ', ← hpodd]
  have he := congrArg (eval₂ i x) (modByMonic_add_div (OddLegendre.cubic lambda ^ m) (X ^ p))
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X] at he
  have he' : r.eval₂ i x + x ^ p * (correction lambda p).eval₂ i x =
      ((OddLegendre.cubic lambda) ^ m).eval₂ i x := by
    simpa only [r, m, correction, eval₂_pow] using he
  let : Invertible x := invertibleOfNonzero hx
  have hr : r.natDegree ≤ p - 2 := natDegree_modByMonic_X_pow_le _ p hpge hf
  have href : (infinityRemainder lambda p).eval₂ i x⁻¹ * x ^ (p - 2) = r.eval₂ i x := by
    simpa only [infinityRemainder, r, invOf_eq_inv] using eval₂_reflect_mul_pow i x (p - 2) r hr
  rw [hy', ← he', ← href, show x ^ p = x ^ (p - 2) * x ^ 2 by rw [← pow_add]; congr 1; omega]
  field_simp
  ring

#print axioms natDegree_modByMonic_X_pow_le
#print axioms legendre_principal_part

end HartshorneC.DivisorConnection
