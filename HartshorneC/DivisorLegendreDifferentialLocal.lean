module

public import HartshorneC.DivisorLegendreDifferentialAlgebra
public import HartshorneC.DivisorLegendreDifferentialCharts

/-! Regular differentials on the two charts of the Legendre cubic. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open Stacks.AlgebraicGeometry.AffineDifferentials (d_appLE_eq_zero)

namespace HartshorneC.DivisorLegendre

universe u

variable {R : Type u} [CommRing R] (param : R)

local notation "C" => IncidenceLegendre.curve param
local notation "E" => projOf C
local notation "f" => legendreMap param
local notation "Ω" => Scheme.Hom.relativeDifferentials f

set_option backward.isDefEq.respectTransparency false

/-- The universal relative differential on an open of the Legendre curve. -/
abbrev dSection {U : (E).Opens} : Γ(E, U) →+ Γ(Ω, U) :=
  (Scheme.Hom.universalRelativeDerivation f).d

/-- The structure map on each open of the Legendre cubic. -/
abbrev constantSection (U : (E).Opens) := baseToSections f U

theorem dSection_constant {U : (E).Opens} (c : R) :
    dSection param (constantSection param U c) = 0 := by
  exact d_appLE_eq_zero f Ω (Scheme.Hom.universalRelativeDerivation f) ⊤ U
    (by simpa only [(f).preimage_top] using le_top) ((Scheme.ΓSpecIso (.of R)).inv c)

theorem dSection_one {U : (E).Opens} : dSection param (1 : Γ(E, U)) = 0 := by
  rw [← map_one (constantSection param U).hom]
  exact dSection_constant param 1

theorem dSection_mul {U : (E).Opens} (a b : Γ(E, U)) :
    dSection param (a * b) = a • dSection param b + b • dSection param a :=
  (Scheme.Hom.universalRelativeDerivation f).d_mul a b

theorem dSection_sq {U : (E).Opens} (a : Γ(E, U)) :
    dSection param (a ^ 2) = (2 * a) • dSection param a := by
  rw [pow_two, dSection_mul]
  module

theorem dSection_cube {U : (E).Opens} (a : Γ(E, U)) :
    dSection param (a ^ 3) = (3 * a ^ 2) • dSection param a := by
  rw [pow_succ, dSection_mul, dSection_sq]
  module

/-- The derivative of the Legendre cubic polynomial at the affine coordinate. -/
def affineSlope : Γ(E, affineOpen param) :=
  3 * affineX param ^ 2 + 2 * (-(1 + constantSection param (affineOpen param) param)) *
    affineX param + constantSection param (affineOpen param) param

/-- The first partial derivative of the infinity chart equation. -/
def infinityPartialX : Γ(E, infinityOpen param) :=
  -(3 * infinityX param ^ 2 + 2 * (-(1 + constantSection param (infinityOpen param) param)) *
      infinityX param * infinityZ param +
    constantSection param (infinityOpen param) param * infinityZ param ^ 2)

/-- The second partial derivative of the infinity chart equation. -/
def infinityPartialZ : Γ(E, infinityOpen param) :=
  1 - ((-(1 + constantSection param (infinityOpen param) param)) * infinityX param ^ 2 +
    2 * constantSection param (infinityOpen param) param * infinityX param * infinityZ param)

theorem affine_jacobian (hΔ : IsUnit (C).Δ) :
    Ideal.span {-affineSlope param, 2 * affineY param} = ⊤ := by
  let W := (C).map (constantSection param (affineOpen param)).hom
  have hW : IsUnit W.Δ := by
    exact (WeierstrassCurve.map_Δ C (constantSection param (affineOpen param)).hom).symm ▸
      hΔ.map (constantSection param (affineOpen param)).hom
  let x := affineX param
  let y := affineY param
  have he := affine_equation param
  have h : y ^ 2 + W.a₁ * x * y + W.a₃ * y -
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 := by
    simp only [W, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, IncidenceLegendre.curve,
      map_zero, zero_mul, add_zero, map_neg, map_add, map_one, x, y]
    linear_combination he
  simpa only [W, x, y, affineSlope, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, IncidenceLegendre.curve, map_zero,
    zero_mul, zero_sub, add_zero, map_neg, map_add, map_one] using
    span_jacobian_zChart_eq_top W hW x y h

theorem infinity_jacobian (hΔ : IsUnit (C).Δ) :
    Ideal.span {infinityPartialX param, infinityPartialZ param} = ⊤ := by
  let W := (C).map (constantSection param (infinityOpen param)).hom
  have hW : IsUnit W.Δ := by
    exact (WeierstrassCurve.map_Δ C (constantSection param (infinityOpen param)).hom).symm ▸
      hΔ.map (constantSection param (infinityOpen param)).hom
  let x := infinityX param
  let z := infinityZ param
  have he := infinity_equation param
  have h : z + W.a₁ * x * z + W.a₃ * z ^ 2 -
      (x ^ 3 + W.a₂ * x ^ 2 * z + W.a₄ * x * z ^ 2 + W.a₆ * z ^ 3) = 0 := by
    simp only [W, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, IncidenceLegendre.curve,
      map_zero, zero_mul, add_zero, map_neg, map_add, map_one, x, z]
    linear_combination he
  simpa only [W, x, z, infinityPartialX, infinityPartialZ, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, IncidenceLegendre.curve, map_zero, mul_zero, zero_mul, zero_sub,
    add_zero, map_neg, map_add, map_one] using span_jacobian_yChart_eq_top W hW x z h

theorem affine_differential_relation :
    (-affineSlope param) • dSection param (affineX param) +
      (2 * affineY param) • dSection param (affineY param) = 0 := by
  have h := congrArg (dSection param) (affine_equation param)
  have hc : dSection param (constantSection param (affineOpen param) param) = 0 :=
    dSection_constant param param
  simp only [map_sub, map_add, map_zero, dSection_mul, dSection_sq, dSection_cube,
    dSection_one, hc, add_zero, smul_zero, zero_add] at h
  rw [← h]
  unfold affineSlope
  module

theorem infinity_differential_relation :
    infinityPartialX param • dSection param (infinityX param) +
      infinityPartialZ param • dSection param (infinityZ param) = 0 := by
  have h := congrArg (dSection param) (infinity_equation param)
  have hc : dSection param (constantSection param (infinityOpen param) param) = 0 :=
    dSection_constant param param
  simp only [map_sub, map_add, map_zero, dSection_mul, dSection_sq, dSection_cube,
    dSection_one, hc, add_zero, smul_zero, zero_add] at h
  rw [← h]
  unfold infinityPartialX infinityPartialZ
  module

/-- The partials in the chart at infinity satisfy the Euler relation on
the cubic. -/
theorem infinity_euler :
    infinityX param * infinityPartialX param + infinityZ param * infinityPartialZ param =
      -(2 * infinityZ param) := by
  unfold infinityPartialX infinityPartialZ
  linear_combination 3 * infinity_equation param

/-- The affine restriction of the normalized global differential. -/
theorem existsUnique_affine_form (hΔ : IsUnit (C).Δ) :
    ∃! w : Γ(Ω, affineOpen param),
      affineY param • w = dSection param (affineX param) ∧
        affineSlope param • w = (2 : Γ(E, affineOpen param)) • dSection param (affineY param) :=
  existsUnique_affine_differential (affine_jacobian param hΔ) (affine_differential_relation param)

/-- The infinity-chart normalization of the same regular differential. -/
theorem existsUnique_infinity_form (hΔ : IsUnit (C).Δ) :
    ∃! w : Γ(Ω, infinityOpen param),
      infinityPartialX param • w = (2 : Γ(E, infinityOpen param)) • dSection param (infinityZ param) ∧
        infinityPartialZ param • w = -(2 : Γ(E, infinityOpen param)) • dSection param (infinityX param) := by
  obtain ⟨w, hw, -⟩ :=
    existsUnique_jacobian_differential (infinity_jacobian param hΔ) (infinity_differential_relation param)
  refine ⟨(-(2 : Γ(E, infinityOpen param))) • w, ⟨?_, ?_⟩, ?_⟩
  · rw [smul_comm, hw.2]
    module
  · rw [smul_comm, hw.1]
  · intro v hv
    apply eq_of_jacobian_smul (infinity_jacobian param hΔ)
    · rw [smul_comm (infinityPartialX param), hw.2, hv.1]
      module
    · rw [smul_comm (infinityPartialZ param), hw.1, hv.2]

#print axioms existsUnique_affine_form
#print axioms existsUnique_infinity_form

end HartshorneC.DivisorLegendre
