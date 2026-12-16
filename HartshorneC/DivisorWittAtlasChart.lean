module

public import HartshorneC.DivisorWittChartBridge
public import HartshorneC.DivisorWittFrameTransition
public import HartshorneC.DivisorWittCharts
public import HartshorneC.DivisorWittDividedCech

/-! The local square-coordinate lift and the primitive of a dual normal
test on an affine chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ReflexiveModules HartshorneC.Cech

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2] {X Y : Scheme.{u}}
  {i : X ⟶ Y} {j : X ⟶ wittProjectiveSpace k} {M : Y.Modules}

local notation "p" => j ≫ wittProjectiveStructure k
local notation "Ω" => Scheme.Hom.relativeDifferentials p
local notation "L" => coordinateLine j

/-- The reduced chart data and a compatible lifted frame, independent of
the choice of the square roots or the normal test. -/
structure ParameterChartLift (red : M ⟶ (Scheme.Modules.pushforward i).obj L) (U : Y.Opens) where
  isAffineOpen : IsAffineOpen U
  isAffineOpen_fibre : IsAffineOpen (i ⁻¹ᵁ U)
  fibre_ne_bot : i ⁻¹ᵁ U ≠ ⊥
  pivot : Fin 4
  second : Fin 4
  pivots_ne : pivot ≠ second
  lies_in_chart : i ⁻¹ᵁ U ≤ j ⁻¹ᵁ wittCoordinateOpen k pivot
  frame : Γ(M, U)
  frame_bijective : ∀ (W : Y.Opens) (h : W ≤ U), Function.Bijective
    (fun x : Γ(Y, W) => x • restrictSection h frame)
  reduced_frame_bijective : ∀ (W : Y.Opens) (h : W ≤ U), Function.Bijective
    (fun x : Γ(X, i ⁻¹ᵁ W) => x • fiberSection red W (restrictSection h frame))
  parameter : let : Algebra k Γ(X, i ⁻¹ᵁ U) := parameterChartAlgebra p _
    Polynomial k →ₐ[k] Γ(X, i ⁻¹ᵁ U)
  parameter_etale : let : Algebra k Γ(X, i ⁻¹ᵁ U) := parameterChartAlgebra p _
    parameter.Etale
  differential : Γ(Ω, i ⁻¹ᵁ U) ≃ₗ[Γ(X, i ⁻¹ᵁ U)] Γ(X, i ⁻¹ᵁ U)
  parameter_normalized : differentialCoefficient p differential (parameter Polynomial.X) = 1
  squares : ∀ x : Γ(X, i ⁻¹ᵁ U), ∃ a b, x = a ^ 2 + parameter Polynomial.X * b ^ 2
  second_unit : IsUnit (differentialCoefficient p differential (pullbackRatio j pivot lies_in_chart second))


end HartshorneC.WittCurve
