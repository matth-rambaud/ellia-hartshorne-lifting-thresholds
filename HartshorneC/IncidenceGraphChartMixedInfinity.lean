module

public import HartshorneC.IncidenceGraphChartMixedFinite
public import HartshorneC.IncidenceGraphChartDoubleCover

/-! The Frobenius graph on the product of the source infinity and target finite charts. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph
open HartshorneC.DivisorLegendre (affineOpen infinityOpen overlapOpen resFunction chartRingIso)
open HartshorneC.DivisorConnection (doubleCoverU doubleCover_overlap)
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass (chartY_projectionOf)

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (param : k)

local notation "q" => frobenius k p param
local notation "F" => relativeFrobenius p param
local notation "G" => relativeFrobeniusGraph p k param
local notation "S" => product param q
local notation "π₁" => pullback.fst (family param).map (family q).map
local notation "π₂" => pullback.snd (family param).map (family q).map

/-- Pulling the target reciprocal coordinate back to the source raises it to the p-th power. -/
theorem relativeFrobenius_appLE_doubleCoverU [PerfectRing k p]
    {V : (family param).total.Opens} (h : V ≤ infinityOpen param)
    (hF : V ≤ F ⁻¹ᵁ infinityOpen q) :
    (F).appLE (infinityOpen q) V hF (doubleCoverU q) =
      resFunction h (doubleCoverU param) ^ p := by
  let h0 : infinityOpen param ≤ F ⁻¹ᵁ infinityOpen q :=
    (relativeFrobenius_preimage_infinityOpen p param).ge
  let i := (F).appLE (infinityOpen q) (infinityOpen param) h0
  have H := ConcreteCategory.congr_hom (chartRingIso_appLE (infinityChart q) (infinityChart param)
    F (infinityFrobenius p param) (infinityChart_relativeFrobenius p param) h0) (chartDoubleU q)
  have he (r : k) : (chartRingIso (infinityChart r)).hom (chartDoubleU r) = doubleCoverU r :=
    chartRingIso_chartDoubleU r
  let e := (chartRingIso (infinityChart param)).hom
  have hh : i (doubleCoverU q) = doubleCoverU param ^ p := calc
    _ = i ((chartRingIso (infinityChart q)).hom (chartDoubleU q)) := (congrArg i.hom (he q)).symm
    _ = e (infinityFrobenius p param (chartDoubleU q)) := H
    _ = e (chartDoubleU param ^ p) := congrArg e.hom (infinityFrobenius_doubleCoverU p param)
    _ = e (chartDoubleU param) ^ p := e.hom.map_pow _ _
    _ = _ := congrArg (· ^ p) (he param)
  calc
    _ = resFunction h (i (doubleCoverU q)) :=
      (appLE_resFunction_source F h0 h (doubleCoverU q)).symm
    _ = _ := by rw [hh, map_pow]

/-- The product of the infinity chart of the source with the finite chart of the target. -/
abbrev infinityFiniteProductOpen : (S).affineOpens :=
  productSpecOpen (family param).map (family q).map (infinityChart param) (affineChart q)
    (chartY_projectionOf (curve param)) (affineChart_projection q)

local notation "U" => (infinityFiniteProductOpen p param).val

/-- The reciprocal coordinate of the first factor on the mixed product chart. -/
def infinityFiniteLeftU : Γ(S, U) :=
  (π₁).appLE (infinityOpen param) U
    (productSpecOpen_le_fst_preimage _ _ _ _ (chartY_projectionOf (curve param)) (affineChart_projection q))
    (doubleCoverU param)

/-- The finite horizontal coordinate of the second factor on the mixed product chart. -/
def infinityFiniteRightX : Γ(S, U) :=
  (π₂).appLE (affineOpen q) U
    (productSpecOpen_le_snd_preimage _ _ _ _ (chartY_projectionOf (curve param)) (affineChart_projection q))
    (DivisorLegendre.affineX q)

/-- On the mixed chart the Frobenius graph satisfies `x₂ u₁ᵖ − 1 = 0`. -/
theorem infinityFiniteProduct_graph_mem [PerfectRing k p] [IsSeparated (family q).map] :
    infinityFiniteRightX p param * infinityFiniteLeftU p param ^ p - 1 ∈
      (G).ker.ideal (infinityFiniteProductOpen p param) := by
  haveI := isClosedImmersion_relativeFrobeniusGraph p k param
  let V := G ⁻¹ᵁ U
  have h₁ : U ≤ π₁ ⁻¹ᵁ infinityOpen param :=
    productSpecOpen_le_fst_preimage _ _ _ _ (chartY_projectionOf (curve param)) (affineChart_projection q)
  have h₂ : U ≤ π₂ ⁻¹ᵁ affineOpen q :=
    productSpecOpen_le_snd_preimage _ _ _ _ (chartY_projectionOf (curve param)) (affineChart_projection q)
  have hu : V ≤ infinityOpen param := relativeFrobeniusGraph_preimage_le_fst p param h₁
  have hFx : V ≤ F ⁻¹ᵁ affineOpen q := relativeFrobeniusGraph_preimage_le_snd p param h₂
  have hFu : V ≤ F ⁻¹ᵁ infinityOpen q := (relativeFrobenius_preimage_infinityOpen p param).symm ▸ hu
  have hFo : V ≤ F ⁻¹ᵁ overlapOpen q := by
    change V ≤ F ⁻¹ᵁ (affineOpen q ⊓ infinityOpen q)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf hFx hFu
  have huG : (G).app U (infinityFiniteLeftU p param) = resFunction hu (doubleCoverU param) :=
    relativeFrobeniusGraph_app_fst p param h₁ _
  have hxG : (G).app U (infinityFiniteRightX p param) =
      (F).appLE _ V hFx (DivisorLegendre.affineX q) :=
    relativeFrobeniusGraph_app_snd p param h₂ _
  have h := congrArg ((F).appLE (overlapOpen q) V hFo).hom (doubleCover_overlap q).1
  simp only [map_mul, map_one] at h
  have hl : overlapOpen q ≤ affineOpen q := inf_le_left
  have hr : overlapOpen q ≤ infinityOpen q := inf_le_right
  have Hx := appLE_resFunction_target F hFo hl hFx (DivisorLegendre.affineX q)
  have Hu := appLE_resFunction_target F hFo hr hFu (doubleCoverU q)
  have h := (congrArg₂ (· * ·) Hu Hx).symm.trans h
  rw [relativeFrobenius_appLE_doubleCoverU p param hu hFu] at h
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  change ((G).app U).hom _ = 0
  simp only [map_sub, map_one, map_mul, map_pow]
  change (G).app U (infinityFiniteRightX p param) * (G).app U (infinityFiniteLeftU p param) ^ p - 1 = 0
  rw [hxG, huG, mul_comm, h, sub_self]

#print axioms infinityFiniteProduct_graph_mem

end HartshorneC.IncidenceGraphChart
