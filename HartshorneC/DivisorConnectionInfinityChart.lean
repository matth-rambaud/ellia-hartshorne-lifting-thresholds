module

public import HartshorneC.DivisorLegendreDifferentialGlobal

/-!
# The double-cover coordinates on the projective Legendre chart

The projective chart `Y ≠ 0` has coordinates `tau = x / y` and `sigma = 1 / y`.
Here we construct `u, v` as regular functions on that chart, and show that on
the overlap they are `u = 1 / x` and `v = y / x ^ 2`. The expressions of the
normalized differential follow on the open where the second partial is a unit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open HartshorneC.DivisorLegendre

namespace HartshorneC.DivisorConnection

universe u

variable {R : Type u} [CommRing R] (param : R)

local notation "C" => IncidenceLegendre.curve param
local notation "E" => projOf C
local notation "U∞" => infinityOpen param
local notation "Λ" => constantSection param U∞ param
local notation "τ" => infinityX param
local notation "σ" => infinityZ param
local notation "Ω" => Scheme.Hom.relativeDifferentials (legendreMap param)

/-- The regular reciprocal of the affine coordinate, extended to infinity. -/
def doubleCoverU : Γ(E, U∞) := τ ^ 2 - (1 + Λ) * τ * σ + Λ * σ ^ 2

/-- The unit factor of the double-cover cubic. -/
def doubleCoverUnit : Γ(E, U∞) :=
  (1 - doubleCoverU param) * (1 - Λ * doubleCoverU param)

/-- The regular extension of `y / x ^ 2` to the infinity chart. -/
def doubleCoverV : Γ(E, U∞) := τ * doubleCoverUnit param

private theorem sigma_eq_mul_doubleCoverU : σ = τ * doubleCoverU param := by
  have h := infinity_equation param
  change σ - (τ ^ 3 - (1 + Λ) * τ ^ 2 * σ + Λ * τ * σ ^ 2) = 0 at h
  unfold doubleCoverU
  linear_combination h

private theorem doubleCoverU_eq_mul_unit : doubleCoverU param = τ ^ 2 * doubleCoverUnit param := by
  conv_lhs => unfold doubleCoverU
  rw [sigma_eq_mul_doubleCoverU param]
  unfold doubleCoverUnit
  ring

/-- The double-cover unit is already invertible on the projective chart `Y ≠ 0`. -/
theorem isUnit_doubleCoverUnit : IsUnit (doubleCoverUnit param) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨1 + ((1 + Λ) - Λ * doubleCoverU param) * τ ^ 2, ?_⟩
  calc
    _ = doubleCoverUnit param + ((1 + Λ) - Λ * doubleCoverU param) *
      (τ ^ 2 * doubleCoverUnit param) := by ring
    _ = 1 := by rw [← doubleCoverU_eq_mul_unit]; unfold doubleCoverUnit; ring

/-- The equation on the projective chart in double-cover coordinates. -/
theorem doubleCover_equation :
    doubleCoverV param ^ 2 = doubleCoverU param * doubleCoverUnit param := by
  rw [doubleCoverV]
  conv_rhs => rw [doubleCoverU_eq_mul_unit param]
  ring

/-- The two regular functions have the desired expressions on the overlap
with the finite chart. Both identities are stated without division in the
coordinate ring. -/
theorem doubleCover_overlap :
    let l : overlapOpen param ≤ affineOpen param := inf_le_left
    let r : overlapOpen param ≤ U∞ := inf_le_right
    resFunction r (doubleCoverU param) * resFunction l (affineX param) = 1 ∧
      resFunction r (doubleCoverV param) * resFunction l (affineX param) ^ 2 =
        resFunction l (affineY param) := by
  let l : overlapOpen param ≤ affineOpen param := inf_le_left
  let r : overlapOpen param ≤ U∞ := inf_le_right
  obtain ⟨hx, hy⟩ : resFunction l (affineX param) = resFunction r τ * resFunction l (affineY param) ∧
      resFunction r σ * resFunction l (affineY param) = 1 := overlap_coordinate_change param
  have hσ := congrArg (resFunction r) (sigma_eq_mul_doubleCoverU param)
  have huv := congrArg (resFunction r) (doubleCoverU_eq_mul_unit param)
  have hv := congrArg (resFunction r) (show doubleCoverV param = τ * doubleCoverUnit param by rfl)
  simp only [map_mul, map_pow] at hσ huv hv
  change resFunction r (doubleCoverU param) * resFunction l (affineX param) = 1 ∧
    resFunction r (doubleCoverV param) * resFunction l (affineX param) ^ 2 =
      resFunction l (affineY param)
  constructor
  · rw [hx, ← mul_assoc, mul_comm (resFunction r (doubleCoverU param)), ← hσ, hy]
  · rw [hx, hv]
    calc
      _ = (resFunction r τ * (resFunction r τ ^ 2 * resFunction r (doubleCoverUnit param))) *
          resFunction l (affineY param) ^ 2 := by ring
      _ = _ := by
        rw [← huv, ← hσ, pow_two, ← mul_assoc, hy, one_mul]

/-- The projective normalization is the double-cover relation `du = -v ω`
where the second partial is invertible. The form normalized in the existing
Legendre module restricts on the finite chart to `dx / y`. -/
theorem doubleCover_differential {W : (E).Opens} (hW : W ≤ U∞)
    (ω : Γ(Ω, U∞))
    (hω : infinityPartialZ param • ω = -(2 : Γ(E, U∞)) • dSection param τ)
    (hpartial : IsUnit (resFunction hW (infinityPartialZ param))) :
    dSection param (resFunction hW (doubleCoverU param)) =
      -(resFunction hW (doubleCoverV param) • resDifferential param hW ω) := by
  let u := doubleCoverU param
  let v := doubleCoverV param
  let e := doubleCoverUnit param
  let slope := -(1 + Λ) + 2 * Λ * u
  have hdΛ : dSection param Λ = 0 := dSection_constant param param
  have hdE : dSection param e = slope • dSection param u := by
    dsimp only [e, doubleCoverUnit, slope, u]
    simp only [dSection_mul, map_sub, dSection_one, hdΛ, smul_zero, add_zero,
      zero_sub]
    module
  have hpartial' : infinityPartialZ param = 1 - τ ^ 2 * slope := by
    unfold infinityPartialZ
    rw [sigma_eq_mul_doubleCoverU param]
    dsimp only [slope, u]
    ring
  have hdU := congrArg (dSection param) (doubleCoverU_eq_mul_unit param)
  change dSection param u = dSection param (τ ^ 2 * e) at hdU
  rw [dSection_mul, dSection_sq, hdE] at hdU
  have hh : infinityPartialZ param • dSection param u = (2 * v) • dSection param τ := by
    rw [hpartial', sub_smul, one_smul]
    nth_rw 1 [hdU]
    dsimp only [v, doubleCoverV, e]
    module
  have hδ : infinityPartialZ param • dSection param u =
      infinityPartialZ param • -(v • ω) := by
    rw [smul_neg, smul_comm (infinityPartialZ param), hω, neg_smul, smul_neg, neg_neg, smul_smul,
      mul_comm v 2]
    exact hh
  have h := congrArg (resDifferential param hW) hδ
  simp only [map_neg, resDifferential_smul, resDifferential_d] at h
  obtain ⟨P, hP⟩ := hpartial
  rw [← hP] at h
  have hi := congrArg ((↑P⁻¹ : Γ(E, W)) • ·) h
  simpa only [smul_smul, Units.inv_mul, one_smul] using hi

#print axioms doubleCover_equation
#print axioms isUnit_doubleCoverUnit
#print axioms doubleCover_overlap
#print axioms doubleCover_differential

end HartshorneC.DivisorConnection
