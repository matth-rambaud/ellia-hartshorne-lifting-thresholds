module

public import HartshorneC.OddLegendrePowerSeries
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The divided differential in a formal parameter

An exact reduction by `p` makes the reduction of a quotient by `p` unique.
This identifies the coefficient of degree `p - 1` in the reduction of the
divided pullback of a differential along a lift of the Frobenius parameter.
-/

@[expose] public noncomputable section

open scoped Polynomial

namespace HartshorneC.OddLegendre

open PowerSeries

variable {k R : Type*} [Field k] [CommRing R]

/-- The kernel of reduction is the image of multiplication by `p`, and two
quotients by `p` have the same reduction. -/
structure ExactPrimeReduction (red : R →+* k) (p : ℕ) : Prop where
  kernel_eq_multiples : ∀ x, red x = 0 ↔ ∃ z, x = (p : R) * z
  mul_eq_iff : ∀ x z, (p : R) * x = (p : R) * z ↔ red x = red z

/-- Exact reduction by `p` lifts coefficientwise to formal power series. -/
theorem ExactPrimeReduction.map_eq_zero_iff {red : R →+* k} {p : ℕ}
    (hr : ExactPrimeReduction red p) (s : PowerSeries R) :
    s.map red = 0 ↔ ∃ h : PowerSeries R, s = C (p : R) * h := by
  constructor
  · intro hs
    have hz (n : ℕ) : red (coeff n s) = 0 := by
      rw [← coeff_map, hs, map_zero]
    choose z hz using fun n => (hr.kernel_eq_multiples (coeff n s)).1 (hz n)
    refine ⟨PowerSeries.mk z, PowerSeries.ext fun n => ?_⟩
    rw [coeff_C_mul, coeff_mk, hz]
  · rintro ⟨h, rfl⟩
    apply PowerSeries.ext
    intro n
    rw [coeff_map, coeff_C_mul, map_zero]
    exact (hr.kernel_eq_multiples _).2 ⟨_, rfl⟩

/-- Uniqueness of the reduction of a series divided by `p`. -/
theorem ExactPrimeReduction.mul_C_eq_iff {red : R →+* k} {p : ℕ}
    (hr : ExactPrimeReduction red p) (s t : PowerSeries R) :
    C (p : R) * s = C (p : R) * t ↔ s.map red = t.map red := by
  constructor
  · intro h
    apply PowerSeries.ext
    intro n
    rw [coeff_map, coeff_map, ← hr.mul_eq_iff, ← coeff_C_mul, ← coeff_C_mul, h]
  · intro h
    apply PowerSeries.ext
    intro n
    rw [coeff_C_mul, coeff_C_mul, hr.mul_eq_iff, ← coeff_map, ← coeff_map, h]

/-- Below degree `p`, a series evaluated at `X^p` contributes only its constant term. -/
theorem coeff_subst_X_pow_mul (p n : ℕ) (hn : n < p) (g s : PowerSeries k) :
    coeff n ((g.subst (X ^ p)) * s) = g.constantCoeff * coeff n s := by
  have hp : p ≠ 0 := by omega
  rw [coeff_mul, Finset.sum_eq_single (0, n)]
  · simp [coeff_zero_eq_constantCoeff_apply, hp]
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
    have hi : 0 < i := by
      by_contra! h
      obtain rfl : i = 0 := by omega
      have : j = n := by omega
      exact hne (by simp [this])
    rw [coeff_subst_X_pow hp, ite_eq_right (Nat.not_dvd_of_pos_of_lt hi (by omega)), zero_mul]
  · simp

/-- The coefficient of degree `p - 1` of the reduced divided pullback of
`g(u) du`, where `u = X^p + p*h`. -/
theorem coeff_divided_pullback (p : ℕ) (hp : 0 < p) [CharP k p] (g h : PowerSeries k) :
    coeff (p - 1) ((g.subst (X ^ p)) * (X ^ (p - 1) + derivative h)) = g.constantCoeff := by
  have hpcast : ((p - 1 : ℕ) : k) + 1 = 0 := calc
    _ = ((p - 1 + 1 : ℕ) : k) := by rw [Nat.cast_add, Nat.cast_one]
    _ = (p : k) := by rw [show p - 1 + 1 = p by omega]
    _ = 0 := CharP.cast_eq_zero k p
  rw [coeff_subst_X_pow_mul p _ (by omega), map_add, coeff_X_pow_self, coeff_derivative,
    hpcast, mul_zero, add_zero, mul_one]

private theorem map_derivative (red : R →+* k) (s : PowerSeries R) :
    (derivative s).map red = derivative (s.map red) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_natCast, map_one]

/-- The pullback of `g(u) du` along a lift of the Frobenius parameter is divisible by `p`. -/
theorem exists_divided_pullback (red : R →+* k) (p : ℕ) [CharP k p]
    (hr : ExactPrimeReduction red p) (g u : PowerSeries R) (hu : u.map red = X ^ p) :
    ∃ D : PowerSeries R, C (p : R) * D = (g.subst u) * derivative u := by
  have hzero : (derivative u).map red = 0 := by
    rw [map_derivative, hu, derivative_X_pow, CharP.cast_eq_zero k p, map_zero, zero_mul]
  obtain ⟨d, hd⟩ := (hr.map_eq_zero_iff _).1 hzero
  refine ⟨g.subst u * d, ?_⟩
  rw [hd]
  ring

/-- If `u` reduces to `X^p`, then any quotient by `p` of the pullback of
`g(u) du` reduces to a series with coefficient of degree `p - 1` equal to
`g(0)` reduced to `k`. -/
theorem coeff_map_divided_pullback (red : R →+* k) (p : ℕ) (hp : 0 < p) [CharP k p]
    (hr : ExactPrimeReduction red p) (g u D : PowerSeries R)
    (hu : u.map red = X ^ p) (hD : C (p : R) * D = (g.subst u) * derivative u) :
    coeff (p - 1) (D.map red) = red g.constantCoeff := by
  obtain ⟨h, hh⟩ := (hr.map_eq_zero_iff (u - X ^ p)).1 (by simp [hu])
  have huv : u = X ^ p + C (p : R) * h := by
    rw [← hh]
    ring
  have hderiv : derivative u = C (p : R) * (X ^ (p - 1) + derivative h) := by
    rw [huv, map_add, derivative_X_pow, Derivation.leibniz, derivative_C, smul_zero,
      add_zero, smul_eq_mul, ← mul_add]
  have hexact : D.map red = ((g.subst u) * (X ^ (p - 1) + derivative h)).map red := by
    apply (hr.mul_C_eq_iff _ _).1
    rw [hD, hderiv]
    ring
  have hpSq : (p : R) ^ 2 = 0 := by
    rw [pow_two, ← mul_zero (p : R), hr.mul_eq_iff, map_natCast, CharP.cast_eq_zero, map_zero]
  have hus : PowerSeries.HasSubst u := by
    show IsNilpotent u.constantCoeff
    refine ⟨2, ?_⟩
    rw [huv, map_add, map_pow, constantCoeff_X, zero_pow hp.ne', zero_add, map_mul,
      constantCoeff_C, mul_pow, hpSq, zero_mul]
  rw [hexact, map_mul, PowerSeries.map_subst hus]
  change coeff (p - 1) (((g.map red).subst (u.map red)) *
    (X ^ (p - 1) + derivative h).map red) = _
  rw [hu, map_add, map_pow, map_X, map_derivative, coeff_divided_pullback p hp]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- A formal lift of the Frobenius parameter cannot have a divided pullback
that reduces to a scalar multiple of the local Legendre differential. -/
theorem divided_pullback_ne_legendre (red : R →+* k) (p : ℕ) (hp : p.Prime)
    (hp₂ : p ≠ 2) [CharP k p] (hr : ExactPrimeReduction red p)
    (g u D : PowerSeries R) (hu : u.map red = X ^ p)
    (hg : red g.constantCoeff ≠ 0) (hD : C (p : R) * D = (g.subst u) * derivative u)
    (param a : k) (hparam : (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (y : PowerSeries k) (hy₀ : y.constantCoeff ≠ 0)
    (hy : y ^ 2 = ↑((cubic param).comp (Polynomial.X + Polynomial.C a))) (c : k) :
    D.map red ≠ C c * y⁻¹ := by
  intro h
  apply hg
  rw [← coeff_map_divided_pullback red p hp.pos hr g u D hu hD, h, coeff_C_mul,
    coeff_inv_eq_zero p hp hp₂ param a hparam y hy₀ hy, mul_zero]

#print axioms coeff_map_divided_pullback
#print axioms divided_pullback_ne_legendre

end HartshorneC.OddLegendre
