module

public import HartshorneC.IncidenceGraphFrameDifference
public import HartshorneC.IncidenceGraphTwist
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Basic

/-! Frames for the Frobenius graph difference on the special Legendre product. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph HartshorneC.IncidenceGraphTwist
open Stacks.Divisors (differenceTwist' negativeTwistIso IsEffectiveCartierDivisor)
open Stacks.SheafOfModules (GeneratorSections generatorMapIso generatorRestrict
  generatorMapIso_restrict generatorRatioUnit_mapIso)
open Stacks.RelativeVeryAmple (tensorModulesMapIso)

namespace HartshorneC.IncidenceGraphFrame

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
  (hp₂ : p ≠ 2) (param : k) (h₀ : param ≠ 0) (h₁ : param ≠ 1)

local notation "X₀" => product param (frobenius k p param)
local notation "IΓ" => Scheme.Hom.ker (relativeFrobeniusGraph p k param)
local notation "IB" => boundary param (frobenius k p param)
local notation "Δ" => frobeniusGraphDifference p k hp₂ param h₀ h₁

/-- The tensor-power representation of the graph difference equals the usual divisor
sheaf tensored with the boundary ideal. -/
def graphDifferenceIsoDifferenceTwist : Δ ≅ differenceTwist' IΓ IB := by
  have hE := isElliptic_family_frobenius p k hp₂ param h₀ h₁
  have : IsProper (family (frobenius k p param)).map := hE.1
  have : SmoothOfRelativeDimension 1 (family (frobenius k p param)).map := hE.2.1
  have : IsEffectiveCartierDivisor IB := isEffectiveCartierDivisor_boundary _ _
  letI := isInvertible_frobeniusBoundaryLine p k hp₂ param h₀ h₁
  letI := isInvertibleModule_of_isInvertible (boundaryLine param (frobenius k p param))
  exact tensorModulesMapIso X₀ (Iso.refl _) ((Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow
    (X₀).presheaf (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X₀)
    (boundaryLine param (frobenius k p param)) (-1)).symm ≪≫ negativeTwistIso IB)

/-- The frame of the actual graph difference on a chart, given principal equations for the
graph ideal and the boundary ideal. -/
def graphDifferenceFrame {U : (X₀).affineOpens} (a : LocalEquation IΓ U) (b : LocalEquation IB U) :
    GeneratorSections (X₀).toRingedSpace Δ U.val :=
  generatorMapIso (graphDifferenceIsoDifferenceTwist p k hp₂ param h₀ h₁).symm U.val
    (differenceFrame a b)

/-- The explicit local frame trivializes the actual graph difference on every smaller open. -/
theorem graphDifferenceFrame_generates {U : (X₀).affineOpens}
    (a : LocalEquation IΓ U) (b : LocalEquation IB U) (V : (X₀).Opens) (h : V ≤ U.val) :
    Function.Bijective (fun c : Γ(X₀, V) => c •
      ((Δ).presheaf.map (homOfLE h).op).hom
        (graphDifferenceFrame p k hp₂ param h₀ h₁ a b).val) :=
  (graphDifferenceFrame p k hp₂ param h₀ h₁ a b).property V h

/-- The transition scalar of the graph difference frames agrees with the Cartier transition
scalar for the two equations on each chart. -/
theorem graphDifferenceFrame_transition {U U' : (X₀).affineOpens}
    (a : LocalEquation IΓ U) (b : LocalEquation IB U)
    (a' : LocalEquation IΓ U') (b' : LocalEquation IB U') {V : (X₀).Opens}
    (h : V ≤ U.val) (h' : V ≤ U'.val) :
    transitionScalar (generatorRestrict Δ h (graphDifferenceFrame p k hp₂ param h₀ h₁ a b))
        (generatorRestrict Δ h' (graphDifferenceFrame p k hp₂ param h₀ h₁ a' b')) =
      differenceTransition a b a' b' h h' := by
  unfold graphDifferenceFrame transitionScalar differenceTransition
  rw [← generatorMapIso_restrict, ← generatorMapIso_restrict, generatorRatioUnit_mapIso]

/-- Over any field receiving the overlap ring injectively, the actual graph line bundle's
transition scalar is the ratio of the two graph-minus-boundary equations. -/
theorem graphDifferenceFrame_transition_eq_div {U U' : (X₀).affineOpens}
    (a : LocalEquation IΓ U) (b : LocalEquation IB U)
    (a' : LocalEquation IΓ U') (b' : LocalEquation IB U') {V : (X₀).Opens}
    (h : V ≤ U.val) (h' : V ≤ U'.val) {K : Type u} [Field K]
    (φ : Γ(X₀, V) →+* K) (hφ : Function.Injective φ) :
    φ (transitionScalar (generatorRestrict Δ h (graphDifferenceFrame p k hp₂ param h₀ h₁ a b))
        (generatorRestrict Δ h' (graphDifferenceFrame p k hp₂ param h₀ h₁ a' b'))) =
      (φ (a.restrictSection h) / φ (b.restrictSection h)) /
        (φ (a'.restrictSection h') / φ (b'.restrictSection h')) := by
  rw [graphDifferenceFrame_transition]
  exact map_differenceTransition_eq_div a b a' b' h h' φ hφ

#print axioms graphDifferenceFrame_generates
#print axioms graphDifferenceFrame_transition_eq_div

end HartshorneC.IncidenceGraphFrame
