module

public import HartshorneC.DivisorConnectionFiniteDifferential
public import HartshorneC.DivisorConnectionGraphEquationCover
public import HartshorneC.DivisorConnectionRationalFrames

/-! Read the chart cancellation against the Cartier equation chosen on each basic open. -/

@[expose] public noncomputable section

open Polynomial
open scoped Polynomial

namespace HartshorneC.DivisorConnection

variable {k R K M : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [Field K] [Algebra k K] [AddCommGroup M] [Module K M] [Module k M]

@[simp] theorem rationalDlog_one (d : Derivation k K M) : rationalDlog d 1 = 0 := by
  simp [rationalDlog]

/-- On each finite basic open the regular multiple is obtained by subtracting
`dlog` of exactly the equation used to define its Cartier frame. -/
theorem finiteChart_logarithmic_cancellation (i : R →ₐ[k] K) (d : Derivation k K M)
    (p : ℕ) [CharP K p] (G : k[X]) (z x w y c : R) (omega : M) (chart : GraphEquationChart)
    (hw : w ^ 2 = (G.map (algebraMap k R)).eval z)
    (hy : (y ^ p) ^ 2 = (G.map (algebraMap k R)).eval (x ^ p))
    (hu : IsUnit (chart.test (G.map (algebraMap k R)) z (x ^ p) w (y ^ p)))
    (hz : i z ≠ i (x ^ p)) (hwy : i w ≠ i (y ^ p)) (h2w : 2 * i w ≠ 0)
    (hω : d (i z) = (2 * i w) • omega) :
    ∃ r : R, i r • omega = ((i w + i (y ^ p)) / (i z - i (x ^ p)) + i c) • omega -
      rationalDlog d (i (chart.equation z (x ^ p) w (y ^ p))) := by
  let GR := G.map (algebraMap k R)
  cases chart with
  | offFirst =>
      change IsUnit (z - x ^ p) at hu
      obtain ⟨u, hu⟩ := hu
      refine ⟨(w + y ^ p) * ↑u⁻¹ + c, ?_⟩
      simp only [GraphEquationChart.equation, map_add, map_mul, map_units_inv, hu, map_sub,
        map_one, rationalDlog_one, sub_zero, div_eq_mul_inv]
  | offSecond =>
      change IsUnit (w - y ^ p) at hu
      obtain ⟨r, hr⟩ := off_graph_regular_coefficient i.toRingHom GR z (x ^ p) w (y ^ p) hw hy hu hz
      have hr' : i r = (i w + i (y ^ p)) / (i z - i (x ^ p)) := hr
      refine ⟨r + c, ?_⟩
      rw [GraphEquationChart.equation, map_one, rationalDlog_one, sub_zero, map_add, hr']
  | nonbranch =>
      change IsUnit (w + y ^ p) at hu
      simpa only [GraphEquationChart.equation, map_sub] using
        finite_nonbranch_logarithmic_cancellation i d p GR z (x ^ p) w (y ^ p) x c omega
          rfl hw hy hu hz hω
  | branch =>
      change IsUnit ((secant GR (x ^ p)).eval z) at hu
      simpa only [GraphEquationChart.equation, map_sub] using
        finite_branch_logarithmic_cancellation i d p G z (x ^ p) w (y ^ p) y c omega
          rfl hw hy hu hz hwy h2w hω

/-- The two logarithms at the infinity crossing combine to the logarithm
of the equation for the graph minus the infinity fibre. -/
theorem both_infinity_logarithmic_quotient (i : R →ₐ[k] K) (d : Derivation k K M)
    (p : ℕ) [CharP K p] (e : k[X]) (z a w b v rho : R) (omega : M)
    (hbpow : b = v ^ p)
    (hw : w ^ 2 = z * (e.map (algebraMap k R)).eval z)
    (hb : b ^ 2 = a * (e.map (algebraMap k R)).eval a)
    (he : IsUnit ((e.map (algebraMap k R)).eval z))
    (hD : IsUnit ((secant (Polynomial.X * e.map (algebraMap k R)) a).eval z))
    (hz : i z ≠ 0) (hw' : i w ≠ 0) (hza : i z ≠ i a) (hwb : i w ≠ i b)
    (h2 : (2 : K) ≠ 0) (hω : d (i z) = -(2 * i w) • omega) :
    ∃ r : R, i r • omega = (i w / i z - (i w + i b) / (i z - i a) - i rho) • omega -
      rationalDlog d ((i w - i b) / i w) := by
  obtain ⟨r, hr⟩ := both_infinity_logarithmic_cancellation i d p e z a w b v rho omega
    hbpow hw hb he hD hz hw' hza hwb h2 hω
  refine ⟨r, ?_⟩
  rw [hr, rationalDlog_div d (sub_ne_zero.mpr hwb) hw']
  abel

#print axioms finiteChart_logarithmic_cancellation
#print axioms both_infinity_logarithmic_quotient

end HartshorneC.DivisorConnection
