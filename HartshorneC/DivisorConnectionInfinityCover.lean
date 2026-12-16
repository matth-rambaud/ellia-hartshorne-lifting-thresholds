module

public import HartshorneC.DivisorConnectionInfinityOpen
public import HartshorneC.DivisorConnectionInfinityPoints

/-! Points with both factors at infinity belong to the infinity connection open. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphChart
open HartshorneC.DivisorLegendre (affineOpen infinityOpen)
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorConnection

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] (p : ℕ) [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "X₀" => product param q
local notation "π₁" => pullback.fst (family param).map (family q).map
local notation "π₂" => pullback.snd (family param).map (family q).map
local notation "U" => (infinityProductOpen p param).val
local notation "W" => (bothInfinityConnectionOpen p param).val
local notation "r₁" => infinityProductPullLeft p param
local notation "r₂" => targetInfinityPullRight param q (chartY (curve param)) (chartY_projectionOf (curve param))
local notation "c₂" => targetInfinityConstants param q (chartY (curve param)) (chartY_projectionOf (curve param))
local notation "G" => (targetInfinityCubic q).map c₂
local notation "a" => r₁ (doubleCoverU param) ^ p
local notation "z" => r₂ (doubleCoverU q)
local notation "partialZ" => DivisorLegendre.infinityPartialZ q

/-- If both projections miss the finite chart, the two factors in the
simultaneous-infinity test function have residue value one. -/
theorem mem_bothInfinityConnectionOpen (P : X₀)
    (hf₁ : π₁ P ∉ affineOpen param) (hf₂ : π₂ P ∉ affineOpen q) : P ∈ W := by
  have hcover (r : k) (Q : (family r).total) (hf : Q ∉ affineOpen r) : Q ∈ infinityOpen r := by
    have ht : Q ∈ affineOpen r ⊔ infinityOpen r := by rw [DivisorLegendre.affineOpen_sup_infinityOpen]; trivial
    exact ht.resolve_left hf
  have hP : P ∈ U := by
    change P ∈ (productSpecOpen (family param).map (family q).map (chartY (curve param))
      (chartY (curve q)) (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))).val
    rw [productSpecOpen_eq_inf, ← Scheme.Hom.image_top_eq_opensRange,
      ← Scheme.Hom.image_top_eq_opensRange]
    exact ⟨hcover param (π₁ P) hf₁, hcover q (π₂ P) hf₂⟩
  let ev := ((X₀).evaluation U P hP).hom
  let hl : U ≤ π₁ ⁻¹ᵁ infinityOpen param :=
    productSpecOpen_le_fst_preimage _ _ _ _ (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))
  let hr : U ≤ π₂ ⁻¹ᵁ infinityOpen q :=
    productSpecOpen_le_snd_preimage _ _ _ _ (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))
  have hau : ev (r₁ (doubleCoverU param)) = 0 := by
    change (X₀).evaluation U P hP ((π₁).appLE _ U hl (doubleCoverU param)) = 0
    rw [appLE_evaluation]
    exact (congrArg ((π₁).residueFieldMap P).hom
      (infinity_evaluation param (π₁ P) (hl hP) hf₁).1).trans (map_zero _)
  have haz : ev a = 0 := by
    rw [map_pow, hau, zero_pow (Fact.out : p.Prime).ne_zero]
  have hz : ev z = 0 := by
    change (X₀).evaluation U P hP ((π₂).appLE _ U hr (doubleCoverU q)) = 0
    rw [appLE_evaluation]
    exact (congrArg ((π₂).residueFieldMap P).hom
      (infinity_evaluation q (π₂ P) (hr hP) hf₂).1).trans (map_zero _)
  have hpz : ev (r₂ partialZ) = 1 := by
    change (X₀).evaluation U P hP ((π₂).appLE _ U hr partialZ) = 1
    rw [appLE_evaluation]
    exact (congrArg ((π₂).residueFieldMap P).hom
      (infinity_evaluation q (π₂ P) (hr hP) hf₂).2.2).trans (map_one _)
  have hD : ev ((secant G a).eval z) = 1 := by
    rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, secant,
      Polynomial.map_divByMonic ev (monic_X_sub_C _), Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, haz, hz]
    change (secant ((G).map ev) 0).eval 0 = 1
    rw [eval_secant_self, Polynomial.map_map, targetInfinityCubic, Polynomial.map_mul, Polynomial.map_X]
    simp [targetInfinityFactor, derivative_mul, Polynomial.map_mul, Polynomial.map_sub]
  change P ∈ (X₀).basicOpen (bothInfinityConnectionTest p param)
  apply ((X₀).evaluation_ne_zero_iff_mem_basicOpen P hP _).mp
  change ev ((secant G a).eval z * r₂ partialZ) ≠ 0
  rw [map_mul, hD, hpz, one_mul]
  exact one_ne_zero

#print axioms mem_bothInfinityConnectionOpen

end HartshorneC.DivisorConnection
