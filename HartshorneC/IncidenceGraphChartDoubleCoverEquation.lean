module

public import HartshorneC.IncidenceGraphChartDoubleCoverBoundary

/-! The double-cover equation on any product with the target infinity chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open HartshorneC.IncidenceLegendre
open HartshorneC.DivisorLegendre (infinityOpen constantSection)
open HartshorneC.DivisorConnection (doubleCoverU doubleCoverV doubleCoverUnit doubleCover_equation
  isUnit_doubleCoverUnit)
open scoped Polynomial

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (param param' : R) (i : Spec (.of A) ⟶ (family param).total)
  (hi : i ≫ (family param).map = Spec.map (algMap R A)) [IsOpenImmersion i]

local notation "S" => product param param'
local notation "U" => (targetInfinityProductOpen param param' i hi).val
local notation "r" => (targetInfinityPullRight param param' i hi).hom

/-- The nonvanishing factor of the target's double-cover equation on the product. -/
def targetInfinityFactor : R[X] := (1 - Polynomial.X) * (1 - Polynomial.C param' * Polynomial.X)

/-- The target cubic of the reciprocal double cover. -/
def targetInfinityCubic : R[X] := Polynomial.X * targetInfinityFactor param'

/-- The constant functions on a product chart using the target infinity chart. -/
def targetInfinityConstants : R →+* Γ(S, U) :=
  (r).comp (constantSection param' (infinityOpen param')).hom

theorem targetInfinityFactor_eval (z : Γ(S, U)) :
    ((targetInfinityFactor param').map (targetInfinityConstants param param' i hi)).eval z =
      (1 - z) * (1 - targetInfinityConstants param param' i hi param' * z) := by
  simp [targetInfinityFactor, Polynomial.map_mul, Polynomial.map_sub]

/-- The two pulled-back target coordinates satisfy the reciprocal double-cover equation. -/
theorem targetInfinityCubic_equation :
    r (doubleCoverV param') ^ 2 = ((targetInfinityCubic param').map
      (targetInfinityConstants param param' i hi)).eval (r (doubleCoverU param')) := by
  rw [targetInfinityCubic, Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X,
    targetInfinityFactor_eval, targetInfinityConstants]
  have h := congrArg r (doubleCover_equation param')
  simp only [doubleCoverUnit, map_mul, map_one, map_sub, map_pow, RingHom.comp_apply] at h ⊢
  exact h

/-- The factor remains a unit on the entire product chart. -/
theorem isUnit_targetInfinityFactor_eval :
    IsUnit (((targetInfinityFactor param').map (targetInfinityConstants param param' i hi)).eval
      (r (doubleCoverU param'))) := by
  rw [targetInfinityFactor_eval, targetInfinityConstants]
  have h := (isUnit_doubleCoverUnit param').map r
  simp only [doubleCoverUnit, map_mul, map_one, map_sub, RingHom.comp_apply] at h ⊢
  exact h

#print axioms targetInfinityCubic_equation
#print axioms isUnit_targetInfinityFactor_eval

end HartshorneC.IncidenceGraphChart
