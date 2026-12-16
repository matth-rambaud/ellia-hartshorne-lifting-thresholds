module

public import HartshorneC.DivisorWittChartBridge
public import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Surjective

/-! A local tangent section is a relative derivation of the section ring. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.AlgebraicGeometry.AffineDifferentials

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false

variable {X S : Scheme.{u}} (p : X ⟶ S) {U : X.Opens}
  (τ : Γ(dualSheaf (Scheme.Hom.relativeDifferentials p), U))

/-- The derivation on a section ring given by a local section of the relative tangent sheaf. -/
def sourceTangentDerivation : Γ(X, U) →+ Γ(X, U) where
  toFun x := evalAt (Scheme.Hom.relativeDifferentials p) τ
    ((Scheme.Hom.universalRelativeDerivation p).d x)
  map_zero' := by
    rw [map_zero]
    exact map_zero ((τ.app (op (Over.mk (𝟙 U)))).hom)
  map_add' x y := by
    rw [map_add, evalAt_add_right]

theorem sourceTangentDerivation_mul (x y : Γ(X, U)) :
    sourceTangentDerivation p τ (x * y) =
      x * sourceTangentDerivation p τ y + y * sourceTangentDerivation p τ x := by
  change evalAt _ τ ((Scheme.Hom.universalRelativeDerivation p).d (x * y)) = _
  rw [(Scheme.Hom.universalRelativeDerivation p).d_mul, evalAt_add_right,
    evalAt_smul_right, evalAt_smul_right]
  rfl

theorem sourceTangentDerivation_appLE {V : S.Opens} (h : U ≤ p ⁻¹ᵁ V) (x : Γ(S, V)) :
    sourceTangentDerivation p τ ((p.appLE V U h).hom x) = 0 := by
  change evalAt _ τ ((Scheme.Hom.universalRelativeDerivation p).d ((p.appLE V U h).hom x)) = 0
  rw [d_appLE_eq_zero _ _ (Scheme.Hom.universalRelativeDerivation p)]
  exact map_zero ((τ.app (op (Over.mk (𝟙 U)))).hom)

theorem sourceTangentDerivation_one : sourceTangentDerivation p τ 1 = 0 := by
  rw [← map_one (p.appLE ⊤ U le_top).hom]
  exact sourceTangentDerivation_appLE p τ le_top 1

#print axioms sourceTangentDerivation_mul
#print axioms sourceTangentDerivation_appLE

end HartshorneC.WittCurve
