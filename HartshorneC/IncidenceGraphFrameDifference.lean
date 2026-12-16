module

public import HartshorneC.IncidenceGraphFrameBasis
public import StacksFrontier.AlgebraicGeometry.NormInvertible.TensorGenerator

/-! Frames and transition units for differences of Cartier divisors. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.Divisors (differenceTwist' divisorSheaf negativeTwist')
open Stacks.SheafOfModules (GeneratorSections generatorRestrict generatorRatioUnit tmulGenerator
  tmulGenerator_restrict generatorRatioUnit_tmulGenerator)

namespace HartshorneC.IncidenceGraphFrame

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {X : Scheme.{u}} {D B : X.IdealSheafData} {U U' : X.affineOpens}

/-- The frame of `𝒪(D − B)` defined by local equations for `D` and `B`. -/
def differenceFrame (a : LocalEquation D U) (b : LocalEquation B U) :
    GeneratorSections X.toRingedSpace (differenceTwist' D B) U.val :=
  tmulGenerator a.divisorGenerator b.idealGenerator

/-- The scalar of the transition from the first chart's frame to the second chart's frame. -/
def differenceTransition (a : LocalEquation D U) (b : LocalEquation B U)
    (a' : LocalEquation D U') (b' : LocalEquation B U') {V : X.Opens}
    (h : V ≤ U.val) (h' : V ≤ U'.val) : Γ(X, V) :=
  (generatorRatioUnit (differenceTwist' D B) V
    (generatorRestrict (differenceTwist' D B) h (differenceFrame a b))
    (generatorRestrict (differenceTwist' D B) h' (differenceFrame a' b'))).val

/-- The transition equation follows from the dual equation for `D` and the ideal equation for
`B`. It holds over the overlap ring before passage to a fraction field. -/
theorem differenceTransition_mul (a : LocalEquation D U) (b : LocalEquation B U)
    (a' : LocalEquation D U') (b' : LocalEquation B U') {V : X.Opens}
    (h : V ≤ U.val) (h' : V ≤ U'.val) :
    differenceTransition a b a' b' h h' * a'.restrictSection h' * b.restrictSection h =
      a.restrictSection h * b'.restrictSection h' := by
  let uD : Γ(X, V) := (generatorRatioUnit (divisorSheaf D) V
    (generatorRestrict (divisorSheaf D) h a.divisorGenerator)
    (generatorRestrict (divisorSheaf D) h' a'.divisorGenerator)).val
  let uB : Γ(X, V) := (generatorRatioUnit (negativeTwist' B) V
    (generatorRestrict (negativeTwist' B) h b.idealGenerator)
    (generatorRestrict (negativeTwist' B) h' b'.idealGenerator)).val
  have hu : differenceTransition a b a' b' h h' = uD * uB := by
    unfold differenceTransition differenceFrame
    rw [tmulGenerator_restrict, tmulGenerator_restrict, generatorRatioUnit_tmulGenerator]
    rfl
  calc
    differenceTransition a b a' b' h h' * a'.restrictSection h' * b.restrictSection h =
        (uD * a'.restrictSection h') * (uB * b.restrictSection h) := by rw [hu]; ring
    _ = a.restrictSection h * b'.restrictSection h' := by
      rw [show uD * a'.restrictSection h' = a.restrictSection h from
        a.divisorGenerator_ratio_mul a' h h',
        show uB * b.restrictSection h = b'.restrictSection h' from b.idealGenerator_ratio_mul b' h h']

/-- In a field containing the overlap ring, the transition scalar is the ratio of the two
Cartier equations for `D − B`. -/
theorem map_differenceTransition_eq_div (a : LocalEquation D U) (b : LocalEquation B U)
    (a' : LocalEquation D U') (b' : LocalEquation B U') {V : X.Opens}
    (h : V ≤ U.val) (h' : V ≤ U'.val) {K : Type u} [Field K]
    (φ : Γ(X, V) →+* K) (hφ : Function.Injective φ) :
    φ (differenceTransition a b a' b' h h') =
      (φ (a.restrictSection h) / φ (b.restrictSection h)) /
        (φ (a'.restrictSection h') / φ (b'.restrictSection h')) := by
  have : Nontrivial Γ(X, V) := φ.domain_nontrivial
  have hne {I : X.IdealSheafData} {W : X.affineOpens} (e : LocalEquation I W)
      (eh : V ≤ W.val) : φ (e.restrictSection eh) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors φ hφ
      (Stacks.Divisors.mem_nonZeroDivisors_res W.property e.regular eh)
  have heq := congrArg φ (differenceTransition_mul a b a' b' h h')
  simp only [map_mul] at heq
  field_simp [hne a' h', hne b h, hne b' h']
  linear_combination heq

#print axioms map_differenceTransition_eq_div

end HartshorneC.IncidenceGraphFrame
