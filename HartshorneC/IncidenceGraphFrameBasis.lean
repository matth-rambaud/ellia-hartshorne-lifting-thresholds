module

public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafSum
public import StacksFrontier.AlgebraicGeometry.NormInvertible.Generators

/-! Generator sections of a Cartier ideal and its inverse from a local equation. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.Divisors
open Stacks.SheafOfModules (DualBasisOne GeneratorSections generatorRestrict generatorRatioUnit
  generatorRatio_spec generatorRatioUnit_val generator_restrict_self)

namespace HartshorneC.IncidenceGraphFrame

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {X : Scheme.{u}} {D : X.IdealSheafData}

/-- A nonzerodivisor generating the ideal of a divisor on an affine chart. -/
structure LocalEquation (D : X.IdealSheafData) (U : X.affineOpens) where
  equation : Γ(X, U.val)
  regular : equation ∈ nonZeroDivisors Γ(X, U.val)
  spans : D.ideal U = Ideal.span {equation}

/-- The transition unit of two frames, read in the scheme's ring of sections. -/
def transitionScalar {L : X.Modules} {V : X.Opens}
    (s t : GeneratorSections X.toRingedSpace L V) : Γ(X, V) :=
  (generatorRatioUnit L V s t).val

namespace LocalEquation

variable {U U' : X.affineOpens} (a : LocalEquation D U)

/-- The basis of the ideal sheaf defined by the local equation. -/
def basis : DualBasisOne X.presheaf (structureSheafRing X.toRingedSpace).property
    (negativeTwist' D) U.val :=
  dualBasisOneOfPrincipal D U a.spans a.regular

@[simp]
theorem idealSheafSection_basis : idealSheafSection D a.basis.e = a.equation := by
  exact ((mem_ideal_iff_exists_idealSheafSection D U a.equation).1
    (a.spans ▸ Ideal.mem_span_singleton_self a.equation)).choose_spec

/-- The equation represented as a generating section of the divisor ideal. -/
def idealGenerator : GeneratorSections X.toRingedSpace (negativeTwist' D) U.val :=
  ⟨a.basis.e, fun _ h => bijective_smulSectionMap_resSection D U a.spans a.regular
    a.idealSheafSection_basis (op (Over.mk (homOfLE h)))⟩

/-- The dual section of the local equation, a frame of the divisor line bundle. -/
def divisorGenerator : GeneratorSections X.toRingedSpace (divisorSheaf D) U.val :=
  generatorSectionsOfDualBasisOne D a.basis

/-- The equation restricted as a function. -/
abbrev restrictSection {V : X.Opens} (h : V ≤ U.val) : Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom a.equation

@[simp]
theorem idealSheafSection_idealGenerator_restrict {V : X.Opens} (h : V ≤ U.val) :
    idealSheafSection D (generatorRestrict (negativeTwist' D) h a.idealGenerator).val =
      a.restrictSection h := by
  exact (idealSheafSection_resSection D (op (Over.mk (homOfLE h))) a.basis.e).trans
    (congrArg (fun y => (X.presheaf.map (homOfLE h).op).hom y) a.idealSheafSection_basis)

theorem canonicalSection_eq_smul_divisorGenerator_restrict {V : X.Opens} (h : V ≤ U.val) :
    ((canonicalSection' D).val (op V) : Γ(divisorSheaf D, V)) =
      a.restrictSection h • (generatorRestrict (divisorSheaf D) h a.divisorGenerator).val := by
  let b := a.basis.restrict (homOfLE h)
  have he : idealSheafSection D b.e = a.restrictSection h :=
    a.idealSheafSection_idealGenerator_restrict h
  have hb := canonicalSection_eq_smul_dualBasisOne_lam D b
  rw [he] at hb
  exact hb

/-- The transition unit for the ideal frames scales the restricted equations in the same order. -/
theorem idealGenerator_ratio_mul (a' : LocalEquation D U') {V : X.Opens}
    (h : V ≤ U.val) (h' : V ≤ U'.val) :
    transitionScalar (generatorRestrict (negativeTwist' D) h a.idealGenerator)
      (generatorRestrict (negativeTwist' D) h' a'.idealGenerator) *
      a.restrictSection h = a'.restrictSection h' := by
  let s := generatorRestrict (negativeTwist' D) h a.idealGenerator
  let t := generatorRestrict (negativeTwist' D) h' a'.idealGenerator
  let u := generatorRatioUnit (negativeTwist' D) V s t
  have hu : t.val = u.val • s.val := by
    change t.val = _
    rw [generatorRatioUnit_val]
    exact generatorRatio_spec _ _ _ _
  let c : Γ(X, V) := u.val
  have hmul := idealSheafSection_smulSectionMap D s.val c
  change idealSheafSection D (c • s.val) = c * idealSheafSection D s.val at hmul
  have hc : t.val = c • s.val := hu
  rw [← hc] at hmul
  calc
    c * a.restrictSection h = c * idealSheafSection D s.val :=
      congrArg (c * ·) (a.idealSheafSection_idealGenerator_restrict h).symm
    _ = idealSheafSection D t.val := hmul.symm
    _ = a'.restrictSection h' := a'.idealSheafSection_idealGenerator_restrict h'

/-- The transition unit for the dual frames scales the equations in the opposite order. -/
theorem divisorGenerator_ratio_mul (a' : LocalEquation D U') {V : X.Opens}
    (h : V ≤ U.val) (h' : V ≤ U'.val) :
    transitionScalar (generatorRestrict (divisorSheaf D) h a.divisorGenerator)
      (generatorRestrict (divisorSheaf D) h' a'.divisorGenerator) *
      a'.restrictSection h' = a.restrictSection h := by
  let s := generatorRestrict (divisorSheaf D) h a.divisorGenerator
  let t := generatorRestrict (divisorSheaf D) h' a'.divisorGenerator
  let u := generatorRatioUnit (divisorSheaf D) V s t
  have hu : t.val = u.val • s.val := by
    change t.val = _
    rw [generatorRatioUnit_val]
    exact generatorRatio_spec _ _ _ _
  have hEq : a'.restrictSection h' • t.val = a.restrictSection h • s.val :=
    (a'.canonicalSection_eq_smul_divisorGenerator_restrict h').symm.trans
      (a.canonicalSection_eq_smul_divisorGenerator_restrict h)
  have hBij : Function.Bijective (fun c : Γ(X, V) => c • s.val) := by
    have hb := s.property V le_rfl
    change Function.Bijective (fun c : Γ(X, V) => c •
      (generatorRestrict (divisorSheaf D) le_rfl s).val) at hb
    simpa only [Stacks.SheafOfModules.generatorRestrict_self] using hb
  let c : Γ(X, V) := u.val
  have hc : t.val = c • s.val := hu
  change c * a'.restrictSection h' = a.restrictSection h
  apply hBij.injective
  change (c * a'.restrictSection h') • s.val = _
  rw [mul_comm c, mul_smul, ← hc]
  exact hEq

end LocalEquation

#print axioms LocalEquation.idealGenerator_ratio_mul
#print axioms LocalEquation.divisorGenerator_ratio_mul

end HartshorneC.IncidenceGraphFrame
