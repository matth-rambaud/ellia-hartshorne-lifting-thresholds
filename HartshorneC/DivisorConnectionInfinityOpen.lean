module

public import HartshorneC.DivisorConnectionMixedChartOpens
public import HartshorneC.DivisorConnectionChartReading
public import HartshorneC.DivisorConnectionGraphEquationCover
public import HartshorneC.IncidenceGraphChartDoubleCover
public import HartshorneC.IncidenceGraphChartDoubleCoverEquation

/-! The neighborhood of the simultaneous infinity section used for the connection. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphChart HartshorneC.IncidenceGraphTwist
open HartshorneC.IncidenceGraphFrame HartshorneC.OddGraph
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorConnection

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (p : ℕ) {k : Type u} [Field k] [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "X₀" => product param q
local notation "f₀" => productProjection param q
local notation "π₂" => pullback.snd (family param).map (family q).map
local notation "Uii" => infinityProductOpen p param
local notation "U" => (Uii).val
local notation "IΓ" => (relativeFrobeniusGraph p k param).ker
local notation "IB" => boundary param q
local notation "r₁" => infinityProductPullLeft p param
local notation "r₂" => targetInfinityPullRight param q (chartY (curve param)) (chartY_projectionOf (curve param))
local notation "c₂" => targetInfinityConstants param q (chartY (curve param)) (chartY_projectionOf (curve param))
local notation "e" => targetInfinityFactor q
local notation "G" => (targetInfinityCubic q).map c₂
local notation "a" => r₁ (doubleCoverU param) ^ p
local notation "b" => r₁ (doubleCoverV param) ^ p
local notation "z" => r₂ (doubleCoverU q)
local notation "w" => r₂ (doubleCoverV q)
local notation "partialZ" => DivisorLegendre.infinityPartialZ q

/-- The selected neighborhood of the simultaneous infinity section is where
both the target partial and the graph secant are units. -/
def bothInfinityConnectionTest : Γ(X₀, U) :=
  (secant G a).eval z * r₂ partialZ

abbrev bothInfinityConnectionOpen : (X₀).affineOpens :=
  (X₀).affineBasicOpen (bothInfinityConnectionTest p param)

local notation "W" => (bothInfinityConnectionOpen p param).val

abbrev bothInfinityConnectionOpen_le : W ≤ U := (X₀).basicOpen_le (bothInfinityConnectionTest p param)

local notation "res" => restrictFunction (bothInfinityConnectionOpen_le p param)

/-- The graph is cut out by the difference in the two scaled vertical coordinates. -/
theorem bothInfinityConnectionOpen_graph [PerfectRing k p] [IsSeparated (family q).map]
    (hb : b ^ 2 = (G).eval a) :
    (IΓ).ideal (bothInfinityConnectionOpen p param) = Ideal.span {res w - res b} := by
  have hw : w ^ 2 = (G).eval z :=
    targetInfinityCubic_equation param q (chartY (curve param)) (chartY_projectionOf (curve param))
  have hz : infinityProductRight p param (chartDoubleU q) = z :=
    targetInfinityRight_doubleCoverU param q (chartY (curve param)) (chartY_projectionOf (curve param))
  have hv : infinityProductRight p param (chartDoubleV q) = w :=
    targetInfinityRight_doubleCoverV param q (chartY (curve param)) (chartY_projectionOf (curve param))
  have hI : (IΓ).ideal Uii = Ideal.span {z - a, w - b} := by
    rw [relativeFrobeniusGraph_ideal_infinityProductOpen_doubleCover p param,
      infinityProductLeft_doubleCoverU, infinityProductLeft_doubleCoverV,
      hz, hv]
  let phi := ((X₀).presheaf.map (homOfLE (bothInfinityConnectionOpen_le p param)).op).hom
  have ht := (X₀).toRingedSpace.isUnit_res_basicOpen (bothInfinityConnectionTest p param)
  change IsUnit (phi ((secant G a).eval z * r₂ partialZ)) at ht
  rw [map_mul] at ht
  have hD : IsUnit (phi ((secant G a).eval z)) := isUnit_of_mul_isUnit_left ht
  rw [← (IΓ).map_ideal_basicOpen Uii (bothInfinityConnectionTest p param), hI, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton]
  change Ideal.span {phi (z - a), phi (w - b)} = Ideal.span {phi w - phi b}
  rw [← map_sub phi]
  exact graphEquationChart_span_eq_singleton phi .branch G z a w b hw hb hD

/-- The geometric boundary is cut out by the target scaled vertical coordinate. -/
theorem bothInfinityConnectionOpen_boundary [IsSeparated (family q).map] :
    (IB).ideal (bothInfinityConnectionOpen p param) = Ideal.span {res w} :=
  ideal_basicOpen_eq_span IB Uii (bothInfinityConnectionTest p param) _
    (boundary_ideal_targetInfinityProductOpen_doubleCoverV param q (chartY (curve param)) (chartY_projectionOf (curve param)))

/-- On the selected basic open the target differential is read by the second partial. -/
theorem bothInfinityConnectionOpen_preimage_partial :
    W ≤ π₂ ⁻¹ᵁ (family q).total.basicOpen partialZ := by
  have hU : U ≤ π₂ ⁻¹ᵁ DivisorLegendre.infinityOpen q :=
    productSpecOpen_le_snd_preimage _ _ _ _ (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))
  change (X₀).basicOpen (bothInfinityConnectionTest p param) ≤ π₂ ⁻¹ᵁ (family q).total.basicOpen partialZ
  rw [bothInfinityConnectionTest, Scheme.basicOpen_mul]
  refine inf_le_right.trans ?_
  change (X₀).basicOpen ((π₂).appLE _ _ hU partialZ) ≤ _
  rw [Scheme.basicOpen_appLE]
  exact inf_le_right

#print axioms bothInfinityConnectionOpen_graph
#print axioms bothInfinityConnectionOpen_boundary
#print axioms bothInfinityConnectionOpen_preimage_partial

end HartshorneC.DivisorConnection
