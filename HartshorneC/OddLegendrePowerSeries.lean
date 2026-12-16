module

public import HartshorneC.OddLegendre
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Inverse series on a Legendre curve

If `y` is a unit square root of the translated Legendre cubic, the coefficient
of `X^(p-1)` of `1/y` vanishes at a root of the Legendre coefficient polynomial.
-/

@[expose] public noncomputable section

open scoped Polynomial

namespace HartshorneC.OddLegendre

variable {k : Type*} [Field k]

/-- Below degree `p`, multiplying by a `p`th power of a series has the same
coefficient effect as multiplying by the `p`th power of its constant. -/
theorem coeff_pow_prime_mul (p : ℕ) (hp : p.Prime) [CharP k p]
    (s g : PowerSeries k) (n : ℕ) (hn : n < p) :
    PowerSeries.coeff n (s ^ p * g) = (PowerSeries.constantCoeff s) ^ p * PowerSeries.coeff n g := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (PowerSeries k) p := charP_of_injective_ringHom PowerSeries.C_injective p
  let c := PowerSeries.constantCoeff s
  obtain ⟨r, hr⟩ : PowerSeries.X ∣ s - PowerSeries.C c :=
    PowerSeries.X_dvd_iff.mpr (by simp [c])
  have hs : s = PowerSeries.C c + PowerSeries.X * r := by
    rw [← hr, add_sub_cancel]
  have hfrob : s ^ p = PowerSeries.C (c ^ p) + PowerSeries.X ^ p * r ^ p := by
    calc
      s ^ p = (PowerSeries.C c + PowerSeries.X * r) ^ p := congrArg (· ^ p) hs
      _ = _ := by rw [add_pow_char _ _ p, ← map_pow, mul_pow]
  rw [hfrob, add_mul, map_add, mul_assoc (PowerSeries.X ^ p), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hn), add_zero]

/-- At every translated point where `y` has a nonzero constant term, the
coefficient of `X^(p-1)` in `1/y` vanishes. -/
theorem coeff_inv_eq_zero (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) [CharP k p]
    (param a : k) (hparam : (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (y : PowerSeries k) (hy₀ : PowerSeries.constantCoeff y ≠ 0)
    (hy : y ^ 2 = ↑((cubic param).comp (Polynomial.X + Polynomial.C a))) :
    PowerSeries.coeff (p - 1) y⁻¹ = 0 := by
  let m := (p - 1) / 2
  let q := (cubic param).comp (Polynomial.X + Polynomial.C a)
  have hmod := hp.mod_two_eq_one_iff_ne_two.mpr hp₂
  have hpge := hp.two_le
  have hpm : p = 2 * m + 1 := by dsimp [m]; omega
  have hg : ((q ^ m : k[X]) : PowerSeries k) = y ^ (2 * m) := by
    rw [Polynomial.coe_pow, ← show y ^ 2 = (q : PowerSeries k) from hy, ← pow_mul]
  have heq : y⁻¹ = (y⁻¹) ^ p * ((q ^ m : k[X]) : PowerSeries k) := by
    rw [hg, hpm, pow_succ', mul_assoc, ← mul_pow, PowerSeries.inv_mul_cancel y hy₀,
      one_pow, mul_one]
  rw [heq, coeff_pow_prime_mul p hp _ _ _ (by omega), Polynomial.coeff_coe]
  change _ * ((cubic param).comp (Polynomial.X + Polynomial.C a) ^
    ((p - 1) / 2)).coeff (p - 1) = _
  rw [coeff_cubic_pow_comp_eq_zero p hp hp₂ param a hparam, mul_zero]

#print axioms coeff_inv_eq_zero

end HartshorneC.OddLegendre
