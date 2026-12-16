module

public import HartshorneC.IncidenceGraphChartDoubleCover
public import HartshorneC.IncidenceGraphChartDoubleCoverEquation

/-! The source reciprocal double-cover equation after raising coordinates to Frobenius powers. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open HartshorneC.IncidenceLegendre
open HartshorneC.DivisorLegendre (infinityOpen constantSection baseToSections)
open HartshorneC.DivisorConnection (doubleCoverU doubleCoverV doubleCoverUnit doubleCover_equation)
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass (chartY chartY_projectionOf)
open scoped Polynomial

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] (p : ℕ) [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "S" => product param q
local notation "U" => (infinityProductOpen p param).val
local notation "r₁" => infinityProductPullLeft p param
local notation "r₂" => targetInfinityPullRight param q (chartY (curve param)) (chartY_projectionOf (curve param))
local notation "c₂" => targetInfinityConstants param q (chartY (curve param)) (chartY_projectionOf (curve param))

private theorem reciprocal_cubic_pow {T : Type u} [CommRing T] (c : k →+* T)
    {t : k} {a b : T} (h : b ^ 2 = a * ((1 - a) * (1 - c t * a))) :
    (b ^ p) ^ 2 = a ^ p * ((1 - a ^ p) * (1 - c (t ^ p) * a ^ p)) := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · exact hT.elim _ _
  have : CharP T p := (c.charP_iff_charP p).mp inferInstance
  have H := congrArg (fun x : T => x ^ p) h
  simpa only [pow_right_comm b 2 p, mul_pow, sub_pow_char, one_pow, ← map_pow] using H

/-- The factor maps to the product agree on constant sections on the infinity-infinity chart. -/
theorem infinityProductPull_constants :
    constantSection param (infinityOpen param) ≫ r₁ = constantSection q (infinityOpen q) ≫ r₂ := by
  simp only [baseToSections, infinityProductPullLeft, targetInfinityPullRight, Category.assoc,
    Scheme.Hom.appLE_comp_appLE]
  congr 1
  have happ {f g : S ⟶ Spec (.of k)} (hf : f = g)
      (hl : U ≤ f ⁻¹ᵁ ⊤) (hr : U ≤ g ⁻¹ᵁ ⊤) : f.appLE ⊤ U hl = g.appLE ⊤ U hr := by
    subst g
    rfl
  exact happ pullback.condition _ _

/-- The reciprocal coordinates of the source raised to their p-th powers solve the target cubic. -/
theorem infinityProductLeft_pow_equation :
    (r₁ (doubleCoverV param) ^ p) ^ 2 = ((targetInfinityCubic q).map c₂).eval (r₁ (doubleCoverU param) ^ p) := by
  rw [targetInfinityCubic, Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X, targetInfinityFactor_eval]
  apply reciprocal_cubic_pow p c₂
  have hc : (r₁).hom (constantSection param (infinityOpen param) param) = c₂ param := by
    change (constantSection param (infinityOpen param) ≫ r₁).hom param = _
    rw [infinityProductPull_constants]
    rfl
  have h := congrArg (r₁).hom (doubleCover_equation param)
  simpa only [doubleCoverUnit, map_mul, map_one, map_sub, map_pow, hc] using h

#print axioms infinityProductPull_constants
#print axioms infinityProductLeft_pow_equation

end HartshorneC.IncidenceGraphChart
