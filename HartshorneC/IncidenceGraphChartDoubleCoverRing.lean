module

public import HartshorneC.IncidenceGraphChartBoundary
public import HartshorneC.DivisorConnectionInfinityChart

/-! The two reciprocal double-cover coordinates generate the infinity chart ring. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open HartshorneC.IncidenceLegendre
open HartshorneC.DivisorLegendre (chartRingIso baseToSections baseToSections_eq_chartRingIso infinityOpen)
open HartshorneC.DivisorConnection (doubleCoverU doubleCoverV doubleCoverUnit)

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R : Type u} [CommRing R] (param : R)

local notation "W" => curve param
local notation "A" => ChartYRing W
local notation "τ" => chartYX W
local notation "σ" => chartYZ W
local notation "c" => algebraMap R A param

/-- The extension of `1 / x` to the infinity coordinate ring. -/
def chartDoubleU : A := τ ^ 2 - (1 + c) * τ * σ + c * σ ^ 2

/-- The unit factor in the double-cover equation. -/
def chartDoubleUnit : A := (1 - chartDoubleU param) * (1 - c * chartDoubleU param)

/-- The extension of `y / x ^ 2` to the infinity coordinate ring. -/
def chartDoubleV : A := τ * chartDoubleUnit param

theorem chartYZ_eq_mul_chartDoubleU : σ = τ * chartDoubleU param :=
  chartYZ_eq_chartYX_mul param

theorem chartDoubleU_eq_mul_unit : chartDoubleU param = τ ^ 2 * chartDoubleUnit param := by
  conv_lhs => unfold chartDoubleU
  rw [chartYZ_eq_mul_chartDoubleU]
  unfold chartDoubleUnit
  ring

theorem isUnit_chartDoubleUnit : IsUnit (chartDoubleUnit param) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨1 + ((1 + c) - c * chartDoubleU param) * τ ^ 2, ?_⟩
  calc
    _ = chartDoubleUnit param + ((1 + c) - c * chartDoubleU param) *
      (τ ^ 2 * chartDoubleUnit param) := by ring
    _ = 1 := by rw [← chartDoubleU_eq_mul_unit]; unfold chartDoubleUnit; ring

theorem chartDouble_equation :
    chartDoubleV param ^ 2 = chartDoubleU param * chartDoubleUnit param := by
  rw [chartDoubleV]
  conv_rhs => rw [chartDoubleU_eq_mul_unit]
  ring

/-- The double-cover coordinates `u, v` generate the infinity chart over its coefficient ring. -/
def chartDoubleGenerators : Fin 2 → A := Fin.cases (chartDoubleU param) (fun _ => chartDoubleV param)

/-- A morphism from the infinity chart ring is determined by the double-cover coordinates. -/
theorem chartDoubleGenerators_ext {T : CommRingCat.{u}} {f g : CommRingCat.of A ⟶ T}
    (hC : algMap R A ≫ f = algMap R A ≫ g)
    (huv : ∀ n, f (chartDoubleGenerators param n) = g (chartDoubleGenerators param n)) : f = g := by
  have hc : f c = g c := ConcreteCategory.congr_hom hC param
  have hu : f (chartDoubleU param) = g (chartDoubleU param) := huv 0
  have hv : f (chartDoubleV param) = g (chartDoubleV param) := huv 1
  have he : f (chartDoubleUnit param) = g (chartDoubleUnit param) := by
    simp only [chartDoubleUnit, map_mul, map_sub, map_one, hu, hc]
  have hτ : f τ = g τ := by
    simp only [chartDoubleV, map_mul, he] at hv
    exact (IsUnit.mul_left_inj ((isUnit_chartDoubleUnit param).map g.hom)).mp hv
  have hσ : f σ = g σ := by
    rw [chartYZ_eq_mul_chartDoubleU, map_mul, map_mul, hτ, hu]
  apply chartYGenerators_ext W hC
  intro n
  fin_cases n
  · exact hτ
  · exact hσ

theorem chartRingIso_chartDoubleU :
    (chartRingIso (chartY W)).hom (chartDoubleU param) = doubleCoverU param := by
  let e := (chartRingIso (chartY W)).hom
  have hc : e c = baseToSections (family param).map (infinityOpen param) param :=
    (ConcreteCategory.congr_hom (baseToSections_eq_chartRingIso _ _ (chartY_projectionOf W)) param).symm
  change e (chartDoubleU param) = _
  rw [chartDoubleU]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, hc]
  rfl

theorem chartRingIso_chartDoubleV :
    (chartRingIso (chartY W)).hom (chartDoubleV param) = doubleCoverV param := by
  let e := (chartRingIso (chartY W)).hom
  have hc : e c = baseToSections (family param).map (infinityOpen param) param :=
    (ConcreteCategory.congr_hom (baseToSections_eq_chartRingIso _ _ (chartY_projectionOf W)) param).symm
  have hu : e (chartDoubleU param) = doubleCoverU param := chartRingIso_chartDoubleU param
  change e (chartDoubleV param) = _
  rw [chartDoubleV, chartDoubleUnit]
  simp only [map_sub, map_mul, map_one, hc, hu]
  rfl

#print axioms chartDoubleGenerators_ext
#print axioms chartRingIso_chartDoubleU
#print axioms chartRingIso_chartDoubleV

end HartshorneC.IncidenceGraphChart
