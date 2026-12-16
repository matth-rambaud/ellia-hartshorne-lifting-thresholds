module

public import HartshorneC.OddFormalChart
public import HartshorneC.OddLegendreWitt

/-!
# Witt lifts of the formal Legendre charts

The square-zero kernel of reduction permits one Newton correction of a
series whose reduction is the chosen unit root. The resulting charts
realize the inputs to the divided-pullback obstruction.
-/

@[expose] public noncomputable section

open scoped Polynomial

namespace HartshorneC.OddLegendre

open PowerSeries

variable {R k : Type*} [CommRing R] [Field k]
variable {p : ℕ} [CharP k p] {red : R →+* k}

theorem ExactPrimeReduction.prime_sq_eq_zero (hr : ExactPrimeReduction red p) :
    (p : R) ^ 2 = 0 := by
  rw [pow_two, ← mul_zero (p : R), hr.mul_eq_iff, map_natCast, CharP.cast_eq_zero, map_zero]

theorem ExactPrimeReduction.powerSeries_sq_eq_zero (hr : ExactPrimeReduction red p)
    {s : PowerSeries R} (hs : s.map red = 0) : s ^ 2 = 0 := by
  obtain ⟨r, hr'⟩ := (hr.map_eq_zero_iff s).mp hs
  rw [hr', mul_pow, ← map_pow, hr.prime_sq_eq_zero, map_zero, zero_mul]

theorem ExactPrimeReduction.isUnit_of_ne_zero (hr : ExactPrimeReduction red p)
    (hsurj : Function.Surjective red) {x : R} (hx : red x ≠ 0) : IsUnit x := by
  obtain ⟨z, hz⟩ := hsurj (red x)⁻¹
  have hxz : red (x * z - 1) = 0 := by simp [hz, hx]
  obtain ⟨r, hr'⟩ := (hr.kernel_eq_multiples _).mp hxz
  have hn : IsNilpotent (x * z - 1) := ⟨2, by rw [hr', mul_pow, hr.prime_sq_eq_zero, zero_mul]⟩
  have hu : IsUnit (x * z) := by simpa using hn.isUnit_add_one
  exact ((Commute.all x z).isUnit_mul_iff.mp hu).1

namespace FormalChart

/-- A nonbranch chart lifts to any choices of lifted parameter and first
coordinate over a length-two prime reduction with odd residue characteristic. -/
theorem exists_lift (hr : ExactPrimeReduction red p) (hsurj : Function.Surjective red)
    (hp₂ : p ≠ 2) {param a : R} {param₀ a₀ : k} (hparam : red param = param₀)
    (ha : red a = a₀) (c : FormalChart param₀ a₀) :
    ∃ c' : FormalChart param a, (c'.y : PowerSeries R).map red = (c.y : PowerSeries k) := by
  subst param₀ a₀
  let q := translatedCubic param a
  obtain ⟨z, hz⟩ := PowerSeries.map_surjective red hsurj (c.y : PowerSeries k)
  have hzunit : IsUnit z := isUnit_iff_constantCoeff.mpr (hr.isUnit_of_ne_zero hsurj (by
    change constantCoeff (z.map red) ≠ 0
    rw [hz]
    exact (c.y.isUnit.map constantCoeff).ne_zero))
  have h₂ : IsUnit (2 : R) := hr.isUnit_of_ne_zero hsurj (by rw [map_ofNat]; exact two_ne_zero p hp₂)
  have h₂s : IsUnit (2 : PowerSeries R) := by
    rw [← map_ofNat (C (R := R)) 2]
    exact h₂.map C
  let d := (h₂s.mul hzunit).unit
  let e := (q - z ^ 2) * (↑d⁻¹ : PowerSeries R)
  have he₀ : e.map red = 0 := by
    simp [e, q, hz, c.square_eq]
  have he₂ := hr.powerSeries_sq_eq_zero he₀
  have he : (2 * z) * e = q - z ^ 2 := by
    change (↑d : PowerSeries R) * ((q - z ^ 2) * ↑d⁻¹) = q - z ^ 2
    rw [mul_left_comm, Units.mul_inv, mul_one]
  have hsquare : (z + e) ^ 2 = q := by
    calc
      _ = z ^ 2 + (2 * z) * e + e ^ 2 := by ring
      _ = q := by rw [he, he₂, add_zero, add_sub_cancel]
  let hu : IsUnit (z + e) := (show IsNilpotent e from ⟨2, he₂⟩).isUnit_add_left_of_commute
    hzunit (Commute.all _ _)
  exact ⟨⟨hu.unit, by simpa only [IsUnit.unit_spec] using hsquare⟩, by
    simp only [IsUnit.unit_spec, map_add, he₀, hz, add_zero]⟩

end FormalChart

variable (p k) [Fact p.Prime] [IsAlgClosed k]

local notation "W" => TruncatedWittVector p 2 k
local notation "redW" => wittReduction p k

/-- A Legendre parameter with vanishing Hasse coefficient has genuine unit
charts on the source and Frobenius twist, including for arbitrary lifts of
their first-coordinate origins. In these charts the target (dx/y) gives a
divided pullback incompatible with every scalar multiple of the source (dx/y).
-/
theorem exists_legendre_witt_chart_obstruction (hp₂ : p ≠ 2) :
    ∃ (param a : k) (c : FormalChart param a),
      param ≠ 0 ∧ param ≠ 1 ∧
      (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0 ∧
      ∀ (paramW aW paramW' aW' : W),
        redW paramW = param → redW aW = a →
        redW paramW' = frobenius k p param → redW aW' = frobenius k p a →
        ∃ (s : FormalChart paramW aW) (t : FormalChart paramW' aW'),
          (s.y : PowerSeries W).map redW = (c.y : PowerSeries k) ∧
          (t.y : PowerSeries W).map redW = ((c.map (frobenius k p)).y : PowerSeries k) ∧
          ∀ u : PowerSeries W, u.map redW = X ^ p →
            ∃ D : PowerSeries W,
              C (p : W) * D = ((t.differential : PowerSeries W).subst u) * derivative u ∧
              ∀ m : k, D.map redW ≠ C m * (c.differential : PowerSeries k) := by
  obtain ⟨param, hp₀, hp₁, hh, hob⟩ := exists_legendre_witt_formal_obstruction p k hp₂
  obtain ⟨a, ⟨c⟩⟩ := FormalChart.exists_chart p hp₂ param
  refine ⟨param, a, c, hp₀, hp₁, hh, fun paramW aW paramW' aW' hpw haw hpw' haw' => ?_⟩
  let : ExpChar k p := .prime Fact.out
  have hlift := exactPrimeReduction_witt p k
  have hsurj := wittReduction_surjective p k
  obtain ⟨s, hs⟩ := FormalChart.exists_lift hlift hsurj hp₂ hpw haw c
  obtain ⟨t, ht⟩ := FormalChart.exists_lift hlift hsurj hp₂ hpw' haw' (c.map (frobenius k p))
  refine ⟨s, t, hs, ht, fun u hu => ?_⟩
  rw [FormalChart.differential_eq_inv c]
  apply hob a (c.y : PowerSeries k) (c.y.isUnit.map constantCoeff).ne_zero
    (c.square_eq.trans (translatedCubic_eq param a)) _ u t.differential.isUnit hu

#print axioms FormalChart.exists_lift
#print axioms exists_legendre_witt_chart_obstruction

end HartshorneC.OddLegendre
