module

public import HartshorneC.IncidenceGraphChartCoordinates
public import HartshorneC.IncidenceGraphChartDoubleCoverRing

/-! The boundary ideal written in the regular double-cover coordinate. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphTwist
open HartshorneC.DivisorLegendre (infinityOpen)
open HartshorneC.DivisorConnection (doubleCoverU doubleCoverV)
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped TensorProduct

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (param param' : R) (i : Spec (.of A) ⟶ (family param).total)
  (hi : i ≫ (family param).map = Spec.map (algMap R A)) [IsOpenImmersion i]

/-- Pullback of functions on the target infinity chart to an affine product chart. -/
def targetInfinityPullRight : Γ((family param').total, infinityOpen param') ⟶
    Γ(product param param', (targetInfinityProductOpen param param' i hi).val) :=
  (pullback.snd (family param).map (family param').map).appLE _ _
    (productSpecOpen_le_snd_preimage _ _ _ _ hi (chartY_projectionOf (curve param')))

theorem targetInfinityRight_doubleCoverU :
    targetInfinityRight param param' i hi (chartDoubleU param') =
      targetInfinityPullRight param param' i hi (doubleCoverU param') := by
  have h := ConcreteCategory.congr_hom (productSpecRingIso_inv_rightMap
    (family param).map (family param').map i (chartY (curve param'))
    hi (chartY_projectionOf (curve param'))) (chartDoubleU param')
  refine h.trans ?_
  exact congrArg (targetInfinityPullRight param param' i hi).hom (chartRingIso_chartDoubleU param')

theorem targetInfinityRight_doubleCoverV :
    targetInfinityRight param param' i hi (chartDoubleV param') =
      targetInfinityPullRight param param' i hi (doubleCoverV param') := by
  have h := ConcreteCategory.congr_hom (productSpecRingIso_inv_rightMap
    (family param).map (family param').map i (chartY (curve param'))
    hi (chartY_projectionOf (curve param'))) (chartDoubleV param')
  refine h.trans ?_
  exact congrArg (targetInfinityPullRight param param' i hi).hom (chartRingIso_chartDoubleV param')

/-- The pullback of `v = y / x²` cuts out the boundary on the entire target infinity chart. -/
theorem boundary_ideal_targetInfinityProductOpen_doubleCoverV [IsSeparated (family param').map] :
    (boundary param param').ideal (targetInfinityProductOpen param param' i hi) =
      Ideal.span {targetInfinityPullRight param param' i hi (doubleCoverV param')} := by
  rw [← targetInfinityRight_doubleCoverV, boundary_ideal_targetInfinityProductOpen]
  let r := (targetInfinityProductRingIso param param' i hi).inv.hom.comp (rightMap R A _).hom
  change Ideal.span {r (chartYX (curve param'))} = Ideal.span {r (chartDoubleV param')}
  have hr : IsUnit (r (chartDoubleUnit param')) := (isUnit_chartDoubleUnit param').map r
  rw [chartDoubleV, map_mul, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr hr, Ideal.mul_top]

#print axioms boundary_ideal_targetInfinityProductOpen_doubleCoverV

end HartshorneC.IncidenceGraphChart
