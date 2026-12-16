module

public import HartshorneC.IncidenceGraphChartMixedFinite
public import HartshorneC.DivisorConnectionProductHalfForm
public import HartshorneC.DivisorConnectionGraphBundle

/-! Basic opens on the mixed product charts where the graph is absent. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphChart HartshorneC.IncidenceGraphTwist
open HartshorneC.IncidenceGraphFrame HartshorneC.OddGraph
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorConnection

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Scheme.{u}} (D : X.IdealSheafData) (U : X.affineOpens)

/-- Inverting a section of an ideal makes the restricted ideal the unit ideal. -/
theorem ideal_basicOpen_eq_top_of_mem (r : Γ(X, U.val)) (hr : r ∈ D.ideal U) :
    D.ideal (X.affineBasicOpen r) = ⊤ := by
  rw [← D.map_ideal_basicOpen U r]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr) (X.toRingedSpace.isUnit_res_basicOpen r)

/-- Restricting a principal ideal to a basic open restricts its generator. -/
theorem ideal_basicOpen_eq_span (r w : Γ(X, U.val)) (h : D.ideal U = Ideal.span {w}) :
    D.ideal (X.affineBasicOpen r) = Ideal.span {restrictFunction (X.basicOpen_le r) w} := by
  rw [← D.map_ideal_basicOpen U r, h, Ideal.map_span, Set.image_singleton]

section Legendre

variable (p : ℕ) {k : Type u} [Field k] [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "X₀" => product param q
local notation "π₂" => pullback.snd (family param).map (family q).map
local notation "IΓ" => (relativeFrobeniusGraph p k param).ker
local notation "IB" => boundary param q
local notation "Ufi" => finiteInfinityProductOpen p param
local notation "r₂" => targetInfinityPullRight param q (affineChart param) (affineChart_projection param)

/-- The test function on the finite-infinity chart. Its two factors remove
the graph and allow the target differential to be read in the second coordinate. -/
def finiteInfinityConnectionTest : Γ(X₀, (Ufi).val) :=
  (1 - finiteInfinityLeftX p param ^ p * finiteInfinityRightU p param) *
    r₂ (DivisorLegendre.infinityPartialZ q)

/-- The basic open for the mixed finite-infinity connection formula. -/
abbrev finiteInfinityConnectionOpen : (X₀).affineOpens :=
  (X₀).affineBasicOpen (finiteInfinityConnectionTest p param)

/-- The graph is absent on the selected finite-infinity basic open. -/
theorem finiteInfinityConnectionOpen_graph [IsSeparated (family q).map] :
    (IΓ).ideal (finiteInfinityConnectionOpen p param) = ⊤ :=
  ideal_basicOpen_eq_top_of_mem IΓ Ufi (finiteInfinityConnectionTest p param)
    (Ideal.mul_mem_right _ _ (finiteInfinityProduct_graph_mem p param))

/-- The boundary is principal with equation the restricted `v₂` on the selected open. -/
theorem finiteInfinityConnectionOpen_boundary [IsSeparated (family q).map] :
    (IB).ideal (finiteInfinityConnectionOpen p param) = Ideal.span
      {restrictFunction ((X₀).basicOpen_le (finiteInfinityConnectionTest p param)) (r₂ (doubleCoverV q))} :=
  ideal_basicOpen_eq_span IB Ufi (finiteInfinityConnectionTest p param) _
    (boundary_ideal_targetInfinityProductOpen_doubleCoverV param q (affineChart param) (affineChart_projection param))

/-- The product's connection open maps into the target chart where the
partial used in the double-cover differential is a unit. -/
theorem finiteInfinityConnectionOpen_preimage_partial :
    (finiteInfinityConnectionOpen p param).val ≤
      π₂ ⁻¹ᵁ (family q).total.basicOpen (DivisorLegendre.infinityPartialZ q) := by
  let r := DivisorLegendre.infinityPartialZ q
  have hU : (Ufi).val ≤ π₂ ⁻¹ᵁ DivisorLegendre.infinityOpen q :=
    productSpecOpen_le_snd_preimage _ _ _ _ (affineChart_projection param) (chartY_projectionOf (curve q))
  change (X₀).basicOpen (finiteInfinityConnectionTest p param) ≤ π₂ ⁻¹ᵁ (family q).total.basicOpen r
  rw [finiteInfinityConnectionTest, Scheme.basicOpen_mul]
  refine inf_le_right.trans ?_
  change (X₀).basicOpen ((π₂).appLE _ _ hU r) ≤ _
  rw [Scheme.basicOpen_appLE]
  exact inf_le_right

#print axioms finiteInfinityConnectionOpen_graph
#print axioms finiteInfinityConnectionOpen_boundary
#print axioms finiteInfinityConnectionOpen_preimage_partial

end Legendre

end HartshorneC.DivisorConnection
