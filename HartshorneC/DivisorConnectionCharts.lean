module

public import HartshorneC.DivisorConnectionPrincipalPart
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Graph and point poles in the Legendre chart at infinity

The difference of the two graph coordinates factors two ways on the product
chart. The divided difference and the two local units give explicit regular
representatives after subtracting the logarithmic derivatives. We state
the cancellation over a ring mapping to a field so that the representative
lives in the chart ring, with the original rational expression in the field.
-/

@[expose] public noncomputable section

open Polynomial
open scoped Polynomial

namespace HartshorneC.DivisorConnection

variable {R : Type*} [CommRing R]

/-- The divided difference of a polynomial with its second argument fixed. -/
def secant (G : R[X]) (a : R) : R[X] := G /ₘ (X - C a)

theorem sub_mul_secant (G : R[X]) (z a : R) :
    (z - a) * (secant G a).eval z = G.eval z - G.eval a := by
  have h := congrArg (eval z) (X_sub_C_mul_divByMonic_eq_sub_modByMonic G a)
  simpa only [secant, eval_mul, eval_sub, eval_X, eval_C, modByMonic_X_sub_C_eq_C_eval] using h

theorem derivative_sub_secant (G : R[X]) (z a : R) :
    G.derivative.eval z - (secant G a).eval z =
      (z - a) * (secant G a).derivative.eval z := by
  have h := congrArg (eval z) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative G a)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at h
  unfold secant
  rw [← h]
  ring

@[simp] theorem eval_secant_self (G : R[X]) (a : R) :
    (secant G a).eval a = G.derivative.eval a := by
  have h := derivative_sub_secant G a a
  simp only [sub_self, zero_mul, sub_eq_zero] at h
  exact h.symm

/-- The defining equation of the source and target produces a linear
elimination of either generator of the graph ideal when the matching
factor on the other side is invertible. -/
theorem graph_relation (G : R[X]) (z a w b : R) (hw : w ^ 2 = G.eval z)
    (hb : b ^ 2 = G.eval a) :
    (w - b) * (w + b) = (z - a) * (secant G a).eval z := by
  rw [sub_mul_secant, ← hw, ← hb]
  ring

theorem graph_ideal_eq_of_isUnit_secant (G : R[X]) (z a w b : R)
    (hw : w ^ 2 = G.eval z) (hb : b ^ 2 = G.eval a) (hD : IsUnit ((secant G a).eval z)) :
    Ideal.span ({z - a, w - b} : Set R) = Ideal.span ({w - b} : Set R) := by
  obtain ⟨D, hD⟩ := hD
  have h := graph_relation G z a w b hw hb
  rw [← hD] at h
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff]
    refine ⟨Ideal.mem_span_singleton.mpr ⟨(w + b) * ↑D⁻¹, ?_⟩, Ideal.subset_span⟩
    calc
      z - a = ((z - a) * ↑D) * ↑D⁻¹ := by rw [mul_assoc, D.mul_inv, mul_one]
      _ = _ := by rw [← h, mul_assoc]
  · apply Ideal.span_mono
    exact Set.subset_insert _ _

theorem graph_ideal_eq_of_isUnit_sum (G : R[X]) (z a w b : R)
    (hw : w ^ 2 = G.eval z) (hb : b ^ 2 = G.eval a) (hwb : IsUnit (w + b)) :
    Ideal.span ({z - a, w - b} : Set R) = Ideal.span ({z - a} : Set R) := by
  obtain ⟨S, hS⟩ := hwb
  have h := graph_relation G z a w b hw hb
  rw [← hS] at h
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (by simp), Ideal.mem_span_singleton.mpr
      ⟨(secant G a).eval z * ↑S⁻¹, ?_⟩⟩
    calc
      w - b = ((w - b) * ↑S) * ↑S⁻¹ := by rw [mul_assoc, S.mul_inv, mul_one]
      _ = _ := by rw [h, mul_assoc]
  · apply Ideal.span_mono
    exact Set.singleton_subset_iff.mpr (by simp)

section Rational

variable {K : Type*} [Field K]

/-- Rewrite the uncorrected graph term in the chart with only the source
at infinity and cancel the vertical pole by adding `b / a`. -/
theorem source_infinity_rational_coefficient (a b s t : K) (ha : a ≠ 0)
    (has : a * s - 1 ≠ 0) :
    (t + b / a ^ 2) / (s - a⁻¹) + b / a = (a * t + b * s) / (a * s - 1) := by
  rw [show s - a⁻¹ = (a * s - 1) / a by field_simp]
  field_simp
  ring

/-- After the same correction, the infinity-infinity chart separates the
rational coefficient into the two expected graph and point terms. -/
theorem both_infinity_rational_coefficient (a b z w : K) (ha : a ≠ 0) (hz : z ≠ 0)
    (hza : z ≠ a) :
    (w / z ^ 2 + b / a ^ 2) / (z⁻¹ - a⁻¹) + b / a =
      w / z - (w + b) / (z - a) := by
  have haz : a - z ≠ 0 := sub_ne_zero.mpr hza.symm
  have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
  rw [show z⁻¹ - a⁻¹ = (a - z) / (z * a) by field_simp]
  field_simp
  ring

variable (i : R →+* K)

private theorem map_ne_zero_of_isUnit {x : R} (h : IsUnit x) : i x ≠ 0 :=
  (h.map i).ne_zero

/-- Away from the graph on the finite chart, the coordinate difference in
the second coordinate can remove an apparent pole from the first one. -/
theorem off_graph_regular_coefficient (G : R[X]) (z a w b : R)
    (hw : w ^ 2 = G.eval z) (hb : b ^ 2 = G.eval a)
    (hwb : IsUnit (w - b)) (hz : i z ≠ i a) :
    ∃ r : R, i r = (i w + i b) / (i z - i a) := by
  obtain ⟨U, hU⟩ := hwb
  have hU' : i (U : R) ≠ 0 := map_ne_zero_of_isUnit i U.isUnit
  have hrel := congrArg i (graph_relation G z a w b hw hb)
  rw [← hU] at hrel
  simp only [map_mul, map_add, map_sub] at hrel
  refine ⟨(secant G a).eval z * ↑U⁻¹, ?_⟩
  rw [map_mul, map_units_inv, ← div_eq_mul_inv]
  apply (div_eq_div_iff hU' (sub_ne_zero.mpr hz)).mpr
  simpa [mul_comm] using hrel.symm

/-- At a nonbranch graph point the sum of the second coordinates is
invertible, and the logarithmic pole is that of the first difference. -/
theorem graph_nonbranch_regular_coefficient (G : R[X]) (z a w b : R)
    (hw : w ^ 2 = G.eval z) (hb : b ^ 2 = G.eval a)
    (hwb : IsUnit (w + b)) (hz : i z ≠ i a) :
    ∃ r : R, i r = (i w + i b) / (i z - i a) - (2 * i w) / (i z - i a) := by
  obtain ⟨U, hU⟩ := hwb
  have hU' : i (U : R) ≠ 0 := map_ne_zero_of_isUnit i U.isUnit
  have hrel := congrArg i (graph_relation G z a w b hw hb)
  rw [← hU] at hrel
  simp only [map_mul, map_sub] at hrel
  refine ⟨-((secant G a).eval z * ↑U⁻¹), ?_⟩
  rw [map_neg, map_mul, map_units_inv, ← div_eq_mul_inv, ← sub_div,
    show i w + i b - 2 * i w = -(i w - i b) by ring, neg_div]
  apply congrArg Neg.neg
  apply (div_eq_div_iff hU' (sub_ne_zero.mpr hz)).mpr
  simpa [mul_comm] using hrel.symm

/-- The rational difference between the graph coefficient and its logarithmic
pole lies in the chart ring when the divided difference is invertible. -/
theorem graph_branch_regular_coefficient (G : R[X]) (z a w b : R)
    (hw : w ^ 2 = G.eval z) (hb : b ^ 2 = G.eval a)
    (hD : IsUnit ((secant G a).eval z)) (hz : i z ≠ i a) (hw' : i w ≠ i b) :
    ∃ r : R, i r = (i w + i b) / (i z - i a) - i (G.derivative.eval z) / (i w - i b) := by
  obtain ⟨D, hD⟩ := hD
  have hD' : i (D : R) ≠ 0 := map_ne_zero_of_isUnit i D.isUnit
  have hrel := congrArg i (graph_relation G z a w b hw hb)
  have hder := congrArg i (derivative_sub_secant G z a)
  rw [← hD] at hrel hder
  simp only [map_mul, map_add, map_sub] at hrel hder
  refine ⟨-((secant G a).derivative.eval z * (w + b) * ↑D⁻¹), ?_⟩
  simp only [map_neg, map_mul, map_add, map_units_inv]
  have hfrac : (i w + i b) / (i z - i a) = i (D : R) / (i w - i b) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw')).mpr
    simpa [mul_comm] using hrel
  have hinv : (i z - i a) / (i w - i b) = (i w + i b) / i (D : R) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hw') hD').mpr
    simpa [mul_comm] using hrel.symm
  have hneg : i (D : R) - i (G.derivative.eval z) =
      -((i z - i a) * i ((secant G a).derivative.eval z)) := by rw [← hder]; ring
  rw [hfrac, ← sub_div, hneg, neg_div, mul_comm (i z - i a), mul_div_assoc, hinv, div_eq_mul_inv]
  ring

/-- The rational difference between the infinity point coefficient and its
logarithmic pole is regular where `e(z)` is a unit. Here `w² = z * e(z)`. -/
theorem point_at_infinity_regular_coefficient (e : R[X]) (z w : R)
    (hw : w ^ 2 = z * e.eval z) (he : IsUnit (e.eval z)) (hz : i z ≠ 0) (hw' : i w ≠ 0) :
    ∃ r : R, i r = i w / i z - i ((X * e).derivative.eval z) / i w := by
  obtain ⟨E, hE⟩ := he
  have hE' : i (E : R) ≠ 0 := map_ne_zero_of_isUnit i E.isUnit
  have hrel := congrArg i hw
  rw [← hE] at hrel
  simp only [map_pow, map_mul] at hrel
  have hder : (X * e).derivative.eval z = (E : R) + z * e.derivative.eval z := by
    simp only [derivative_mul, derivative_X, eval_add, eval_mul, eval_X, one_mul, hE]
  refine ⟨-(w * e.derivative.eval z * ↑E⁻¹), ?_⟩
  simp only [map_neg, map_mul, map_units_inv, hder, map_add]
  have hfrac : i w / i z = i (E : R) / i w := by
    apply (div_eq_div_iff hz hw').mpr
    simpa [pow_two, mul_comm] using hrel
  have hinv : i z / i w = i w / i (E : R) := by
    apply (div_eq_div_iff hw' hE').mpr
    simpa [pow_two] using hrel.symm
  rw [hfrac, ← sub_div, sub_add_eq_sub_sub, sub_self, zero_sub, neg_div, mul_comm (i z), mul_div_assoc, hinv,
    div_eq_mul_inv]
  ring

/-- At a point whose source is finite and whose target is infinity, the
extra term relative to the second point pole has a unit denominator. -/
theorem target_infinity_regular_coefficient (e : R[X]) (z w a b : R)
    (hw : w ^ 2 = z * e.eval z) (he : IsUnit (e.eval z))
    (ha : IsUnit (1 - a * z)) (hz : i z ≠ 0) (hw' : i w ≠ 0) :
    ∃ r : R, i r = (i w + i b * (i z) ^ 2) / (i z * (1 - i a * i z))
      - i ((X * e).derivative.eval z) / i w := by
  obtain ⟨rB, hrB⟩ := point_at_infinity_regular_coefficient i e z w hw he hz hw'
  obtain ⟨U, hU⟩ := ha
  have hU' : 1 - i a * i z ≠ 0 := by
    simpa only [hU, map_sub, map_mul, map_one] using map_ne_zero_of_isUnit i U.isUnit
  have hfrac : (i w + i b * (i z) ^ 2) / (i z * (1 - i a * i z)) =
      i w / i z + (i a * i w + i b * i z) / (1 - i a * i z) := by
    rw [div_add_div _ _ hz hU']
    congr 1
    ring
  refine ⟨rB + (a * w + b * z) * ↑U⁻¹, ?_⟩
  simp only [map_add, map_mul, map_units_inv, hrB, hU, map_sub, map_one]
  rw [← div_eq_mul_inv, hfrac]
  abel

/-- At a point whose source is infinity and whose target is finite, the
corrected coefficient is regular as soon as the displayed denominator is a unit. -/
theorem corrected_source_infinity_regular (a b s t rho : R) (ha : i a ≠ 0)
    (has : IsUnit (a * s - 1)) :
    ∃ r : R, i r = (i t + i b / (i a) ^ 2) / (i s - (i a)⁻¹) + i b / i a - i rho := by
  obtain ⟨U, hU⟩ := has
  have hU' : i a * i s - 1 ≠ 0 := by
    simpa only [hU, map_sub, map_mul, map_one] using map_ne_zero_of_isUnit i U.isUnit
  refine ⟨(a * t + b * s) * ↑U⁻¹ - rho, ?_⟩
  simp only [map_sub, map_mul, map_add, map_units_inv, hU, map_one]
  rw [← div_eq_mul_inv, source_infinity_rational_coefficient _ _ _ _ ha hU']

/-- At the intersection the sum of the two corrections is the image of a
regular coefficient. This checks both subtractions on the same ring. -/
theorem both_infinity_regular_coefficient (e : R[X]) (z a w b rho : R)
    (hw : w ^ 2 = z * e.eval z) (hb : b ^ 2 = a * e.eval a)
    (he : IsUnit (e.eval z)) (hD : IsUnit ((secant (X * e) a).eval z))
    (hz : i z ≠ 0) (hw' : i w ≠ 0) (hza : i z ≠ i a) (hwb : i w ≠ i b) :
    ∃ r : R, i r =
      i w / i z - (i w + i b) / (i z - i a) - i rho
        + i ((X * e).derivative.eval z) / (i w - i b)
        - i ((X * e).derivative.eval z) / i w := by
  obtain ⟨rB, hrB⟩ := point_at_infinity_regular_coefficient i e z w hw he hz hw'
  obtain ⟨rΓ, hrΓ⟩ := graph_branch_regular_coefficient i (X * e) z a w b
    (by simpa using hw) (by simpa using hb) hD hza hwb
  refine ⟨rB - rΓ - rho, ?_⟩
  rw [map_sub, map_sub, hrB, hrΓ]
  ring

end Rational

#print axioms graph_ideal_eq_of_isUnit_secant
#print axioms graph_ideal_eq_of_isUnit_sum
#print axioms graph_nonbranch_regular_coefficient
#print axioms corrected_source_infinity_regular
#print axioms target_infinity_regular_coefficient
#print axioms both_infinity_rational_coefficient
#print axioms both_infinity_regular_coefficient

end HartshorneC.DivisorConnection
