module

public import HartshorneC.DivisorConnectionDifferential

/-!
# Connection forms on the finite charts

The regular coefficients from `DivisorConnectionCharts` represent actual
relative differentials after removing the logarithmic pole along either
local generator of the Frobenius graph.
-/

@[expose] public noncomputable section

open Polynomial
open scoped Polynomial

namespace HartshorneC.DivisorConnection

variable {k R K M : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [Field K] [Algebra k K] [AddCommGroup M] [Module K M] [Module k M]

private theorem map_polynomial_eval (i : R →ₐ[k] K) (G : k[X]) (z : R) :
    i ((G.map (algebraMap k R)).eval z) = aeval (i z) G := by
  rw [eval_map, aeval_def]
  change i.toRingHom _ = _
  rw [hom_eval₂]
  congr 1
  ext r
  exact i.commutes r

private theorem map_polynomial_derivative_eval (i : R →ₐ[k] K) (G : k[X]) (z : R) :
    i ((G.map (algebraMap k R)).derivative.eval z) = aeval (i z) G.derivative := by
  rw [derivative_map, map_polynomial_eval]

/-- On the nonbranch part of the finite graph the first-coordinate difference
is a local equation, and removing its logarithmic derivative leaves a regular
multiple of the target form. -/
theorem finite_nonbranch_logarithmic_cancellation (i : R →ₐ[k] K) (d : Derivation k K M)
    (p : ℕ) [CharP K p] (G : R[X]) (z a w b x c : R) (omega : M)
    (hapow : a = x ^ p) (hw : w ^ 2 = G.eval z) (hb : b ^ 2 = G.eval a)
    (hwb : IsUnit (w + b)) (hz : i z ≠ i a) (hω : d (i z) = (2 * i w) • omega) :
    ∃ r : R, i r • omega = ((i w + i b) / (i z - i a) + i c) • omega -
      rationalDlog d (i z - i a) := by
  obtain ⟨r, hr⟩ := graph_nonbranch_regular_coefficient i.toRingHom G z a w b hw hb hwb hz
  have hda : d (i a) = 0 := by rw [hapow, map_pow, derivation_pow_char d p]
  have hlog : rationalDlog d (i z - i a) = (2 * i w / (i z - i a)) • omega := by
    rw [rationalDlog, map_sub, hda, sub_zero, hω, smul_smul, div_eq_mul_inv]
    congr 1
    ring
  refine ⟨r + c, ?_⟩
  have hr' : i r = (i w + i b) / (i z - i a) - 2 * i w / (i z - i a) := hr
  rw [hlog, map_add, ← sub_smul, hr']
  congr 1
  ring

/-- At a branch point the second-coordinate difference is a local equation.
The derivative of the double-cover equation identifies its logarithmic pole. -/
theorem finite_branch_logarithmic_cancellation (i : R →ₐ[k] K) (d : Derivation k K M)
    (p : ℕ) [CharP K p] (G : k[X]) (z a w b y c : R) (omega : M)
    (hbpow : b = y ^ p)
    (hw : w ^ 2 = (G.map (algebraMap k R)).eval z)
    (hb : b ^ 2 = (G.map (algebraMap k R)).eval a)
    (hD : IsUnit ((secant (G.map (algebraMap k R)) a).eval z))
    (hz : i z ≠ i a) (hwb : i w ≠ i b) (h2w : 2 * i w ≠ 0)
    (hω : d (i z) = (2 * i w) • omega) :
    ∃ r : R, i r • omega = ((i w + i b) / (i z - i a) + i c) • omega -
      rationalDlog d (i w - i b) := by
  let GR := G.map (algebraMap k R)
  obtain ⟨r, hr⟩ := graph_branch_regular_coefficient i.toRingHom GR z a w b hw hb hD hz hwb
  have hwK : (i w) ^ 2 = aeval (i z) G := by
    simpa only [map_pow, map_polynomial_eval] using congrArg i hw
  have hdw : d (i w) = i (GR.derivative.eval z) • omega := by
    rw [map_polynomial_derivative_eval]
    simpa only [one_mul] using derivation_doubleCover d G (i z) (i w) 1 omega hwK h2w
      (by simpa only [one_mul] using hω)
  have hdb : d (i b) = 0 := by rw [hbpow, map_pow, derivation_pow_char d p]
  have hlog : rationalDlog d (i w - i b) = (i (GR.derivative.eval z) / (i w - i b)) • omega := by
    rw [rationalDlog, map_sub, hdb, sub_zero, hdw, smul_smul, div_eq_mul_inv]
    congr 1
    ring
  refine ⟨r + c, ?_⟩
  have hr' : i r = (i w + i b) / (i z - i a) - i (GR.derivative.eval z) / (i w - i b) := hr
  rw [hlog, map_add, ← sub_smul, hr']
  congr 1
  ring

/-- Where the source is finite and the target is at infinity, the
logarithmic derivative of the infinity equation cancels the point pole. -/
theorem target_infinity_logarithmic_cancellation (i : R →ₐ[k] K) (d : Derivation k K M)
    (e : k[X]) (z w a b c : R) (omega : M)
    (hw : w ^ 2 = z * (e.map (algebraMap k R)).eval z)
    (he : IsUnit ((e.map (algebraMap k R)).eval z)) (ha : IsUnit (1 - a * z))
    (hz : i z ≠ 0) (hw' : i w ≠ 0) (h2 : (2 : K) ≠ 0) (hω : d (i z) = -(2 * i w) • omega) :
    ∃ r : R, i r • omega =
      ((i w + i b * (i z) ^ 2) / (i z * (1 - i a * i z)) + i c) • omega + rationalDlog d (i w) := by
  let eR := e.map (algebraMap k R)
  obtain ⟨r, hr⟩ := target_infinity_regular_coefficient i.toRingHom eR z w a b hw he ha hz hw'
  have hwK : (i w) ^ 2 = aeval (i z) (X * e) := by
    simpa only [map_pow, map_mul, aeval_X, map_polynomial_eval] using congrArg i hw
  have hmap : (X * e).map (algebraMap k R) = X * eR := by rw [Polynomial.map_mul, map_X]
  have hdw : d (i w) = -i ((X * eR).derivative.eval z) • omega := by
    rw [← hmap, map_polynomial_derivative_eval]
    simpa only [neg_one_mul] using derivation_doubleCover d (X * e) (i z) (i w) (-1) omega hwK
      (mul_ne_zero h2 hw') (by simpa only [neg_one_mul] using hω)
  have hlog : rationalDlog d (i w) = (-(i ((X * eR).derivative.eval z) / i w)) • omega := by
    rw [rationalDlog, hdw, smul_smul, div_eq_mul_inv]
    congr 1
    ring
  refine ⟨r + c, ?_⟩
  have hr' : i r = (i w + i b * (i z) ^ 2) / (i z * (1 - i a * i z))
      - i ((X * eR).derivative.eval z) / i w := hr
  rw [hlog, map_add, ← add_smul, hr']
  congr 1
  ring

#print axioms finite_nonbranch_logarithmic_cancellation
#print axioms finite_branch_logarithmic_cancellation
#print axioms target_infinity_logarithmic_cancellation

end HartshorneC.DivisorConnection
