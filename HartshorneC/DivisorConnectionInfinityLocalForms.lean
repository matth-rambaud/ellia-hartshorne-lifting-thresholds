module

public import HartshorneC.DivisorConnectionFiniteOpen

/-! Scheme-local regular connection forms on charts containing a point at infinity. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace
open HartshorneC.IncidenceGraphFrame
open scoped Polynomial KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k))

local notation "Ω" => Scheme.Hom.relativeDifferentials f
local notation "K" => Y.functionField

/-- A nonzero principal generator on a nonempty affine open of an integral
scheme is a local Cartier equation. -/
def localEquationOfSpan (D : Y.IdealSheafData) (U : Y.affineOpens) (hne : Nonempty U.val)
    (a : Γ(Y, U.val)) (ha : a ≠ 0) (hD : D.ideal U = Ideal.span {a}) : LocalEquation D U := by
  letI : IsDomain Γ(Y, U.val) := Function.Injective.isDomain
    (@Scheme.germToFunctionField Y _ U.val hne).hom (@Scheme.germToFunctionField_injective Y _ U.val hne)
  exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha, hD⟩

/-- Away from both divisors, the chart form requires no logarithmic term. -/
def localEquationOfIdealTop (D : Y.IdealSheafData) (U : Y.affineOpens) (hD : D.ideal U = ⊤) :
    LocalEquation D U := ⟨1, Submonoid.one_mem _, hD.trans Ideal.span_singleton_one.symm⟩

/-- On the source-infinity chart with target finite, the corrected regular
coefficient gives the connection form when both Cartier ideals are the unit ideal. -/
theorem sourceInfinity_exists_local_form (U : Y.affineOpens) (hne : Nonempty U.val)
    (D B : Y.IdealSheafData) (hD : D.ideal U = ⊤) (hB : B.ideal U = ⊤)
    (a b s t rho : Γ(Y, U.val)) (omega : (Ω).val.obj (op U.val))
    (ha : chartGenericAlgHom f U.val hne a ≠ 0) (has : IsUnit (a * s - 1)) :
    letI := genericSpecAlgebra f
    let i := chartGenericAlgHom f U.val hne
    let alpha := ((i t + i b / (i a) ^ 2) / (i s - (i a)⁻¹) + i b / i a - i rho) •
      genericForm f U.val hne omega
    ∃ (l : LocalEquation D U) (l' : LocalEquation B U) (beta : (Ω).val.obj (op U.val)),
      genericForm f U.val hne beta = alpha - rationalDlog (KaehlerDifferential.D k K)
        (equationInFunctionField l hne / equationInFunctionField l' hne) := by
  let := genericSpecAlgebra f
  let := chartAlgebra f U.val
  let i := chartGenericAlgHom f U.val hne
  obtain ⟨r, hr⟩ := corrected_source_infinity_regular i.toRingHom a b s t rho ha has
  obtain ⟨beta, hbeta⟩ := exists_form_of_regular_coefficient f U.val hne omega r
  refine ⟨localEquationOfIdealTop D U hD, localEquationOfIdealTop B U hB, beta, ?_⟩
  change genericForm f U.val hne beta =
    ((i t + i b / (i a) ^ 2) / (i s - (i a)⁻¹) + i b / i a - i rho) • genericForm f U.val hne omega -
      rationalDlog (KaehlerDifferential.D k K) (i 1 / i 1)
  have hr' : i r = (i t + i b / (i a) ^ 2) / (i s - (i a)⁻¹) + i b / i a - i rho := hr
  rw [hbeta, hr', map_one, div_one, rationalDlog_one, sub_zero]

/-- Near target infinity with source finite, the only Cartier equation is
that of the target infinity point. -/
theorem targetInfinity_exists_local_form (U : Y.affineOpens) (hne : Nonempty U.val)
    (D B : Y.IdealSheafData) (hD : D.ideal U = ⊤)
    (e : k[X]) (z w a b c : Γ(Y, U.val)) (omega : (Ω).val.obj (op U.val))
    (hB : B.ideal U = Ideal.span {w})
    (hw : w ^ 2 = z * (chartPolynomial f U.val e).eval z)
    (he : IsUnit ((chartPolynomial f U.val e).eval z)) (ha : IsUnit (1 - a * z))
    (hz : chartGenericAlgHom f U.val hne z ≠ 0) (hw' : chartGenericAlgHom f U.val hne w ≠ 0)
    (h2 : (2 : K) ≠ 0)
    (hω : letI := genericSpecAlgebra f
      let i := chartGenericAlgHom f U.val hne
      KaehlerDifferential.D k K (i z) = -(2 * i w) • genericForm f U.val hne omega) :
    letI := genericSpecAlgebra f
    let i := chartGenericAlgHom f U.val hne
    let alpha := ((i w + i b * (i z) ^ 2) / (i z * (1 - i a * i z)) + i c) • genericForm f U.val hne omega
    ∃ (l : LocalEquation D U) (l' : LocalEquation B U) (beta : (Ω).val.obj (op U.val)),
      genericForm f U.val hne beta = alpha - rationalDlog (KaehlerDifferential.D k K)
        (equationInFunctionField l hne / equationInFunctionField l' hne) := by
  let := genericSpecAlgebra f
  let := chartAlgebra f U.val
  let i := chartGenericAlgHom f U.val hne
  let d := KaehlerDifferential.D k K
  have hw₀ : w ≠ 0 := by
    intro h
    apply hw'
    rw [h, map_zero]
  obtain ⟨r, hr⟩ := target_infinity_logarithmic_cancellation i d e z w a b c
    (genericForm f U.val hne omega) hw he ha hz hw' h2 hω
  obtain ⟨beta, hbeta⟩ := exists_form_of_regular_coefficient f U.val hne omega r
  refine ⟨localEquationOfIdealTop D U hD, localEquationOfSpan B U hne w hw₀ hB, beta, ?_⟩
  change genericForm f U.val hne beta =
    ((i w + i b * (i z) ^ 2) / (i z * (1 - i a * i z)) + i c) • genericForm f U.val hne omega -
      rationalDlog d (i 1 / i w)
  rw [hbeta, hr, map_one, rationalDlog_div d one_ne_zero hw', rationalDlog_one]
  abel

/-- On a neighborhood of the infinity crossing the secant gives the graph
Cartier equation, and `w` is the point equation. The actual ideal-span
identifications enter as the two principal equations on the chart. -/
theorem bothInfinity_exists_local_form (p : ℕ) [CharP k p] (U : Y.affineOpens) (hne : Nonempty U.val)
    (D B : Y.IdealSheafData) (e : k[X]) (z a w b v rho : Γ(Y, U.val))
    (omega : (Ω).val.obj (op U.val))
    (hΓ : D.ideal U = Ideal.span {w - b}) (hB : B.ideal U = Ideal.span {w}) (hbpow : b = v ^ p)
    (hw : w ^ 2 = z * (chartPolynomial f U.val e).eval z)
    (hb : b ^ 2 = a * (chartPolynomial f U.val e).eval a)
    (he : IsUnit ((chartPolynomial f U.val e).eval z))
    (hD : IsUnit ((secant (Polynomial.X * chartPolynomial f U.val e) a).eval z))
    (hz : chartGenericAlgHom f U.val hne z ≠ 0) (hw' : chartGenericAlgHom f U.val hne w ≠ 0)
    (hza : chartGenericAlgHom f U.val hne z ≠ chartGenericAlgHom f U.val hne a)
    (hwb : chartGenericAlgHom f U.val hne w ≠ chartGenericAlgHom f U.val hne b)
    (h2 : (2 : K) ≠ 0)
    (hω : letI := genericSpecAlgebra f
      let i := chartGenericAlgHom f U.val hne
      KaehlerDifferential.D k K (i z) = -(2 * i w) • genericForm f U.val hne omega) :
    letI := genericSpecAlgebra f
    let i := chartGenericAlgHom f U.val hne
    let alpha := (i w / i z - (i w + i b) / (i z - i a) - i rho) • genericForm f U.val hne omega
    ∃ (l : LocalEquation D U) (l' : LocalEquation B U) (beta : (Ω).val.obj (op U.val)),
      genericForm f U.val hne beta = alpha - rationalDlog (KaehlerDifferential.D k K)
        (equationInFunctionField l hne / equationInFunctionField l' hne) := by
  let := genericSpecAlgebra f
  let := chartAlgebra f U.val
  let : CharP K p := charP_of_injective_algebraMap' k p
  let i := chartGenericAlgHom f U.val hne
  let d := KaehlerDifferential.D k K
  have hw₀ : w ≠ 0 := by
    intro h
    exact hw' (by rw [h, map_zero])
  have hwb₀ : w - b ≠ 0 := fun h => hwb (congrArg i (sub_eq_zero.mp h))
  obtain ⟨r, hr⟩ := both_infinity_logarithmic_quotient i d p e z a w b v rho
    (genericForm f U.val hne omega) hbpow hw hb he hD hz hw' hza hwb h2 hω
  obtain ⟨beta, hbeta⟩ := exists_form_of_regular_coefficient f U.val hne omega r
  refine ⟨localEquationOfSpan D U hne (w - b) hwb₀ hΓ, localEquationOfSpan B U hne w hw₀ hB, beta, ?_⟩
  change genericForm f U.val hne beta = (i w / i z - (i w + i b) / (i z - i a) - i rho) •
    genericForm f U.val hne omega - rationalDlog d (i (w - b) / i w)
  rw [hbeta, hr, map_sub]

#print axioms sourceInfinity_exists_local_form
#print axioms targetInfinity_exists_local_form
#print axioms bothInfinity_exists_local_form

end HartshorneC.DivisorConnection
