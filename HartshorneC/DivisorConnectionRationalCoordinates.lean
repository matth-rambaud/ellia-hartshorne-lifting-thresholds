module

public import HartshorneC.DivisorConnectionCharts

/-! Read the same corrected rational coefficient in all choices of double-cover coordinates. -/

@[expose] public noncomputable section

namespace HartshorneC.DivisorConnection

variable {K : Type*} [Field K]

/-- The reciprocal functions give the alternative expression for the finite coordinates. -/
theorem finite_of_infinity_coordinates {u v x y : K} (hx : x ≠ 0)
    (hu : u = x⁻¹) (hv : v = y / x ^ 2) : x = u⁻¹ ∧ y = v / u ^ 2 := by
  subst u v
  constructor
  · rw [inv_inv]
  · rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

/-- The same coordinate identities after taking the Frobenius powers. -/
theorem finite_pow_of_infinity_coordinates {u v x y : K} (p : ℕ) (hx : x ≠ 0)
    (hu : u = x⁻¹) (hv : v = y / x ^ 2) :
    x ^ p = (u ^ p)⁻¹ ∧ y ^ p = v ^ p / (u ^ p) ^ 2 := by
  obtain ⟨hx', hy'⟩ := finite_of_infinity_coordinates hx hu hv
  constructor
  · rw [hx', inv_pow]
  · rw [hy', div_pow, pow_right_comm u 2 p]

/-- The source-infinity coefficient is the original corrected coefficient
when the other factor remains finite. -/
theorem corrected_coefficient_source_infinity {x y s t u v c rho : K} (p : ℕ) (hx : x ≠ 0)
    (hu : u = x⁻¹) (hv : v = y / x ^ 2) (hs : u ^ p * s - 1 ≠ 0)
    (hrho : rho = y ^ p / x ^ p - c) :
    (t + y ^ p) / (s - x ^ p) + c =
      (u ^ p * t + v ^ p * s) / (u ^ p * s - 1) - rho := by
  obtain ⟨ha, hb⟩ := finite_pow_of_infinity_coordinates p hx hu hv
  have huu : u ^ p ≠ 0 := pow_ne_zero p (hu ▸ inv_ne_zero hx)
  have hdiv : y ^ p / x ^ p = v ^ p / u ^ p := by
    rw [ha, hb, div_inv_eq_mul, pow_two]
    field_simp
  have hc : c = v ^ p / u ^ p - rho := by rw [hrho, hdiv]; ring
  calc
    _ = ((t + v ^ p / (u ^ p) ^ 2) / (s - (u ^ p)⁻¹) + v ^ p / u ^ p) - rho := by
      rw [ha, hb, hc]
      ring
    _ = _ := by rw [source_infinity_rational_coefficient _ _ _ _ huu hs]

/-- The target-infinity expression of the corrected coefficient when the
source remains finite. -/
theorem corrected_coefficient_target_infinity {x y s t z w c : K} (p : ℕ) (hs : s ≠ 0)
    (hz : z = s⁻¹) (hw : w = t / s ^ 2) (haz : 1 - x ^ p * z ≠ 0) :
    (t + y ^ p) / (s - x ^ p) + c =
      (w + y ^ p * z ^ 2) / (z * (1 - x ^ p * z)) + c := by
  obtain ⟨hs', ht'⟩ := finite_of_infinity_coordinates hs hz hw
  have hzz : z ≠ 0 := hz ▸ inv_ne_zero hs
  rw [hs', ht']
  have hd : z⁻¹ - x ^ p = (1 - x ^ p * z) / z := by field_simp
  rw [hd]
  apply congrArg (· + c)
  field_simp [hzz, haz]

/-- The corrected finite expression separates into the graph term and point
term in simultaneous infinity coordinates. -/
theorem corrected_coefficient_both_infinity {x y s t u v z w c rho : K} (p : ℕ)
    (hx : x ≠ 0) (hs : s ≠ 0) (hu : u = x⁻¹) (hv : v = y / x ^ 2)
    (hz : z = s⁻¹) (hw : w = t / s ^ 2) (hza : z ≠ u ^ p)
    (hrho : rho = y ^ p / x ^ p - c) :
    (t + y ^ p) / (s - x ^ p) + c = w / z - (w + v ^ p) / (z - u ^ p) - rho := by
  obtain ⟨ha, hb⟩ := finite_pow_of_infinity_coordinates p hx hu hv
  obtain ⟨hs', ht'⟩ := finite_of_infinity_coordinates hs hz hw
  have huu : u ^ p ≠ 0 := pow_ne_zero p (hu ▸ inv_ne_zero hx)
  have hzz : z ≠ 0 := hz ▸ inv_ne_zero hs
  have hdiv : y ^ p / x ^ p = v ^ p / u ^ p := by
    rw [ha, hb, div_inv_eq_mul, pow_two]
    field_simp
  have hc : c = v ^ p / u ^ p - rho := by rw [hrho, hdiv]; ring
  calc
    _ = ((w / z ^ 2 + v ^ p / (u ^ p) ^ 2) / (z⁻¹ - (u ^ p)⁻¹) + v ^ p / u ^ p) - rho := by
      rw [hs', ht', ha, hb, hc]
      ring
    _ = _ := by rw [both_infinity_rational_coefficient _ _ _ _ huu hzz hza]

#print axioms corrected_coefficient_source_infinity
#print axioms corrected_coefficient_target_infinity
#print axioms corrected_coefficient_both_infinity

end HartshorneC.DivisorConnection
