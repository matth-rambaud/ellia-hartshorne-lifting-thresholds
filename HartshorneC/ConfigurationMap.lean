module

public import HartshorneC.IncidenceInterpolationConfiguration
public import HartshorneC.IncidenceAdapted
import Mathlib.Tactic.FinCases

/-! Transport the arrangement and its labels along any extension field.
The surface and the final curve can thus use separate generic coefficients. -/

@[expose] public noncomputable section

open scoped Matrix

namespace HartshorneC.Configuration

variable {p : ℕ} {k K : Type} [Field k] [Field K] {ι : ZMod p →+* k} (D : Configuration ι)
    (η : k →+* K)

def baseExtend (D : Configuration ι) (η : k →+* K) : Configuration (η.comp ι) where
  chart :=
    { matrix := D.chart.matrix.map η
      det_unit := by
        have h := D.chart.det_unit.map η
        rw [η.map_det] at h
        exact h
      x := η ∘ D.chart.x
      y := η ∘ D.chart.y
      x_injective := η.injective.comp D.chart.x_injective
      y_injective := η.injective.comp D.chart.y_injective
      scale := η ∘ D.chart.scale
      scale_ne_zero := fun i => by simpa using D.chart.scale_ne_zero i
      coordinates := by
        intro i
        funext j
        rw [← map_standard_point η ι, ← η.map_mulVec, D.chart.coordinates]
        fin_cases j <;> simp [Pi.smul_apply] }
  slope := η ∘ D.slope
  intercept := η ∘ D.intercept
  slope_ne_zero := fun L => by simpa using D.slope_ne_zero L
  lineScale := fun L => Units.map η.toMonoidHom (D.lineScale L)
  line_coordinates := by
    intro L
    have hu : (D.chart.matrix.map η)⁻¹ = D.chart.matrix⁻¹.map η := by
      apply Matrix.inv_eq_left_inv
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ D.chart.det_unit]
      simp
    funext j
    change ((_ ᵥ* (D.chart.matrix.map η)⁻¹) j) = _
    rw [hu, ← map_standard_line η ι, ← η.map_vecMul, D.line_coordinates]
    fin_cases j <;> simp [Pi.smul_apply]
  scale := η ∘ D.scale
  scale_ne := fun L => by simpa using D.scale_ne L
  scale_inj := η.injective.comp D.scale_inj
  diagonal_inj := by
    intro L M h
    apply D.diagonal_inj
    apply η.injective
    simp only [map_mul]
    exact h

theorem baseExtend_left (i : Option (PrimePoint p)) :
    (D.baseExtend η).leftLine i = (D.leftLine i).map η := by
  cases i <;> simp [leftLine, baseExtend]

theorem baseExtend_right (L : Bool ⊕ PrimeLine p) :
    (D.baseExtend η).rightLine L = (D.rightLine L).map η := by
  rcases L with (_ | _)
  · rename_i h
    cases h <;> simp [rightLine]
  · simp [rightLine, baseExtend]

theorem baseExtend_line (L : LineLabel p) :
    (D.baseExtend η).lineByLabel L = (D.lineByLabel L).map η := by
  cases L
  · exact D.baseExtend_left η _
  · exact D.baseExtend_right η _

theorem edge_baseExtend (i : Option (PrimePoint p)) (L : Bool ⊕ PrimeLine p) :
    edge (η.comp ι) i L ↔ edge ι i L := by
  cases i with
  | none => exact Iff.rfl
  | some i =>
    cases L with
    | inl => exact Iff.rfl
    | inr L =>
      rw [edge, edge, ← map_standard_line η ι, ← map_standard_point η ι,
        ← η.map_dotProduct, map_eq_zero_iff η η.injective]

end HartshorneC.Configuration
