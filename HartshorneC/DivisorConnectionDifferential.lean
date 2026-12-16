module

public import HartshorneC.DivisorConnectionCharts
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Derivation.Basic

/-!
# The differential form at the intersection of the graph and the point divisor

For the Legendre chart at infinity, differentiating the target equation
identifies the two logarithmic derivatives. The chart-ring coefficient from
`DivisorConnectionCharts` therefore represents the regular part of an actual
relative differential, including when the derivation is the universal one.
-/

@[expose] public noncomputable section

open Polynomial
open scoped Polynomial

namespace HartshorneC.DivisorConnection

variable {k K M : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup M] [Module K M] [Module k M]

/-- The logarithmic derivative on the rational chart. -/
def rationalDlog (d : Derivation k K M) (l : K) : M := l⁻¹ • d l

theorem derivation_pow_char (d : Derivation k K M) (p : ℕ) [CharP K p] (x : K) :
    d (x ^ p) = 0 := by
  rw [d.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]

/-- Differentiate a double-cover equation `w² = G(z)` where `dz` is a
multiple of the chosen invariant differential. -/
theorem derivation_doubleCover (d : Derivation k K M) (G : k[X]) (z w epsilon : K) (omega : M)
    (hw : w ^ 2 = aeval z G) (hunit : 2 * w ≠ 0)
    (hω : d z = (epsilon * (2 * w)) • omega) :
    d w = (epsilon * aeval z G.derivative) • omega := by
  have h := congrArg d hw
  rw [d.leibniz_pow, d.map_aeval, ← Nat.cast_smul_eq_nsmul K, hω,
    pow_one, smul_smul, smul_smul] at h
  apply smul_right_injective M hunit
  change (2 * w) • d w = (2 * w) • ((epsilon * aeval z G.derivative) • omega)
  norm_num at h
  rw [smul_smul, h]
  congr 1
  ring

section Infinity

variable {R : Type*} [CommRing R] [Algebra k R]

private theorem map_eval_baseChange (i : R →ₐ[k] K) (P : k[X]) (z : R) :
    i ((P.map (algebraMap k R)).eval z) = aeval (i z) P := by
  rw [eval_map, aeval_def]
  change i.toRingHom _ = _
  rw [hom_eval₂]
  congr 1
  ext r
  exact i.commutes r

/-- The regular coefficient computed on the chart is the true differential
connection form after removing the graph and point logarithmic derivatives.
The target differential is given by `omega = -dz/(2w)` and `b` is the
`p`-th power pulled back along the relative Frobenius. -/
theorem both_infinity_logarithmic_cancellation (i : R →ₐ[k] K) (d : Derivation k K M)
    (p : ℕ) [CharP K p] (e : k[X]) (z a w b v rho : R) (omega : M)
    (hbpow : b = v ^ p)
    (hw : w ^ 2 = z * (e.map (algebraMap k R)).eval z)
    (hb : b ^ 2 = a * (e.map (algebraMap k R)).eval a)
    (he : IsUnit ((e.map (algebraMap k R)).eval z))
    (hD : IsUnit ((secant (X * e.map (algebraMap k R)) a).eval z))
    (hz : i z ≠ 0) (hw' : i w ≠ 0) (hza : i z ≠ i a) (hwb : i w ≠ i b)
    (h2 : (2 : K) ≠ 0) (hω : d (i z) = -(2 * i w) • omega) :
    ∃ r : R, i r • omega =
      (i w / i z - (i w + i b) / (i z - i a) - i rho) • omega
        - rationalDlog d (i w - i b) + rationalDlog d (i w) := by
  let eR := e.map (algebraMap k R)
  obtain ⟨r, hr⟩ := both_infinity_regular_coefficient i.toRingHom eR z a w b rho
    hw hb he hD hz hw' hza hwb
  have hwK : (i w) ^ 2 = aeval (i z) (X * e) := by
    simpa only [map_pow, map_mul, aeval_X, map_eval_baseChange] using congrArg i hw
  have hmap : (X * e).map (algebraMap k R) = X * eR := by
    rw [Polynomial.map_mul, map_X]
  have hder : i ((X * eR).derivative.eval z) = aeval (i z) (X * e).derivative := by
    rw [← hmap, derivative_map, map_eval_baseChange]
  have hdw : d (i w) = -(i ((X * eR).derivative.eval z)) • omega := by
    simpa only [neg_one_mul, hder] using derivation_doubleCover d (X * e) (i z) (i w)
      (-1) omega hwK (mul_ne_zero h2 hw') (by simpa only [neg_one_mul] using hω)
  have hdb : d (i b) = 0 := by rw [hbpow, map_pow, derivation_pow_char d p]
  have hlogΓ : rationalDlog d (i w - i b) =
      (-(i ((X * eR).derivative.eval z) / (i w - i b))) • omega := by
    rw [rationalDlog, map_sub, hdb, sub_zero, hdw, smul_smul, div_eq_mul_inv]
    congr 1
    ring
  have hlogB : rationalDlog d (i w) = (-(i ((X * eR).derivative.eval z) / i w)) • omega := by
    rw [rationalDlog, hdw, smul_smul, div_eq_mul_inv]
    congr 1
    ring
  refine ⟨r, ?_⟩
  rw [hlogΓ, hlogB, ← sub_smul, ← add_smul]
  apply congrArg (· • omega)
  have hr' : i r =
      i w / i z - (i w + i b) / (i z - i a) - i rho
        + i ((X * eR).derivative.eval z) / (i w - i b)
        - i ((X * eR).derivative.eval z) / i w := hr
  rw [hr']
  ring

end Infinity

/-- The expression of the rational connection in the rational frame `1/l`.
This identity is the local compatibility used when two Cartier equations
are read in the same function field. -/
theorem rational_frame_change (d : Derivation k K M) (alpha : M) (s l : K) :
    d (s / l) + (s / l) • alpha =
      l⁻¹ • (d s + s • (alpha - rationalDlog d l)) := by
  simp only [rationalDlog, div_eq_mul_inv, d.leibniz, d.leibniz_inv,
    smul_add, smul_sub, smul_smul, smul_neg, neg_smul, pow_two]
  rw [show s * (l⁻¹ * l⁻¹) = l⁻¹ * s * l⁻¹ by ring, mul_comm s l⁻¹,
    show l⁻¹ * (l⁻¹ * s) = l⁻¹ * s * l⁻¹ by ring]
  abel

#print axioms derivation_doubleCover
#print axioms both_infinity_logarithmic_cancellation
#print axioms rational_frame_change

end HartshorneC.DivisorConnection
