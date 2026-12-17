module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import HartshorneC.IncidenceLegendre
public import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.Basic
public import HartshorneC.DivisorWittSerre
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.DualizingComplex
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyLinear
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic

/-!
# Global relative differentials on the special fibre

The plane cubic has genus one, so one nonzero differential spans the
global sections of its cotangent sheaf.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorLegendre

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] (param : k)

local notation "C" => IncidenceLegendre.curve param
local notation "f" => projectionOf C
local notation "Ω" => Scheme.Hom.relativeDifferentials f

/-- The genus of the smooth plane cubic gives the dimension of its regular
relative differentials over the field of definition. -/
theorem finrank_cohomology_differentials (hΔ : IsUnit (C).Δ) :
    Module.finrank k (cohomologyOverField k f Ω 0) = 1 := by
  let : IsProper f := isProper_projectionOf C
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_projectionOf C hΔ
  let : IsCurve k f := GenusOne.isCurve f (finrank_structureSheafCohomology_projectionOf_zero C)
  have hdim : topologicalKrullDim (projOf C) = 1 :=
    ‹IsCurve k f›.topologicalKrullDim_eq_one
  have hn : ENat.toNat ((topologicalKrullDim (projOf C)).getD 0) = 1 := by rw [hdim]; rfl
  let : (structureSheafModule (projOf C)).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit (projOf C)
  let : (structureSheafModule (projOf C)).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  let : FiniteDimensional k (cohomologyOverField k f (structureSheafModule (projOf C)) 1) :=
    finiteDimensional_cohomologyOverField_of_isProper k f _ 1
  let := Scheme.linearOver f
  have hs := (Stacks.Duality.dualizingModuleHomEquivOfIsProper f
    (structureSheafModule (projOf C))).finrank_eq
  rw [hn, Subspace.dual_finrank_eq] at hs
  rw [← finrank_cohomologyOverField_eq_of_iso k f (WittCurve.smoothCurveDualizingIso f) 0,
    ← (unitHomLinearEquivCohomologyZero k f (Stacks.Duality.dualizingModule f)).finrank_eq,
    hs, ← (structureSheafCohomologyIsoCohomologyOverField k f 1).toLinearEquiv.finrank_eq]
  exact genus_projectionOf C

/-- Every global regular differential on the smooth Legendre cubic over a
field is a scalar multiple of any fixed nonzero global differential. -/
theorem exists_smul_differential (hΔ : IsUnit (C).Δ) {w : Γ(Ω, ⊤)} (hw : w ≠ 0)
    (η : Γ(Ω, ⊤)) : ∃ c : k,
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (f).appTop).hom c • w = η := by
  let e := (cohomologyOverFieldZeroIsoSections k f Ω).toLinearEquiv
  have hw' : e.symm w ≠ 0 := by
    intro hz
    apply hw
    rw [← e.apply_symm_apply w, hz, map_zero]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_cohomology_differentials param hΔ) hw' (e.symm η)
  refine ⟨c, ?_⟩
  have he := congrArg e hc
  rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at he
  exact he

#print axioms finrank_cohomology_differentials
#print axioms exists_smul_differential

end HartshorneC.DivisorLegendre
