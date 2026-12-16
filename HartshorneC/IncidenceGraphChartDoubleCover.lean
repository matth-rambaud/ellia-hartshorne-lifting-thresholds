module

public import HartshorneC.IncidenceGraphChartInfinity
public import HartshorneC.IncidenceGraphChartDoubleCoverBoundary

/-! The Frobenius graph in reciprocal double-cover coordinates. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph
open HartshorneC.DivisorLegendre (infinityOpen)
open HartshorneC.DivisorConnection (doubleCoverU doubleCoverV)
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped TensorProduct

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (param : k)

local notation "q" => frobenius k p param

@[simp]
theorem infinityFrobenius_algebraMap (a : k) :
    infinityFrobenius p param (algebraMap k (infinityRing q) a) =
      algebraMap k (infinityRing param) a :=
  ConcreteCategory.congr_hom (infinityFrobenius_comp_algebraMap p param) a

/-- The reciprocal coordinate pulls back under relative Frobenius to its p-th power. -/
theorem infinityFrobenius_doubleCoverU :
    infinityFrobenius p param (chartDoubleU q) = chartDoubleU param ^ p := by
  have hx : (infinityFrobenius p param).hom (chartYX (curve q)) = chartYX (curve param) ^ p :=
    infinityFrobenius_x p param
  have hz : (infinityFrobenius p param).hom (chartYZ (curve q)) = chartYZ (curve param) ^ p :=
    infinityFrobenius_z p param
  have hC : (infinityFrobenius p param).hom (algebraMap k (infinityRing q) q) =
      algebraMap k (infinityRing param) q := infinityFrobenius_algebraMap p param q
  change (infinityFrobenius p param).hom (chartDoubleU q) = _
  simp only [chartDoubleU, map_add, map_sub, map_mul, map_one, map_pow, hx, hz, hC]
  simp only [frobenius_def, add_pow_char, sub_pow_char, mul_pow, one_pow, map_pow,
    pow_right_comm (chartYX (curve param)) 2 p, pow_right_comm (chartYZ (curve param)) 2 p]

/-- The scaled vertical coordinate also pulls back to its p-th power. -/
theorem infinityFrobenius_doubleCoverV :
    infinityFrobenius p param (chartDoubleV q) = chartDoubleV param ^ p := by
  have hx : (infinityFrobenius p param).hom (chartYX (curve q)) = chartYX (curve param) ^ p :=
    infinityFrobenius_x p param
  have hu : (infinityFrobenius p param).hom (chartDoubleU q) = chartDoubleU param ^ p :=
    infinityFrobenius_doubleCoverU p param
  have hC : (infinityFrobenius p param).hom (algebraMap k (infinityRing q) q) =
      algebraMap k (infinityRing param) q := infinityFrobenius_algebraMap p param q
  change (infinityFrobenius p param).hom (chartDoubleV q) = _
  simp only [chartDoubleV, chartDoubleUnit, map_mul, map_sub, map_one, hx, hu, hC]
  simp only [frobenius_def, sub_pow_char, mul_pow, one_pow, map_pow]

/-- The infinity diagonal chart of the relative Frobenius graph in the double-cover coordinates. -/
theorem relativeFrobeniusGraph_ideal_infinityProductOpen_doubleCover
    [IsSeparated (family q).map] :
    (relativeFrobeniusGraph p k param).ker.ideal (infinityProductOpen p param) =
      Ideal.span
        {infinityProductRight p param (chartDoubleU q) - infinityProductLeft p param (chartDoubleU param) ^ p,
         infinityProductRight p param (chartDoubleV q) - infinityProductLeft p param (chartDoubleV param) ^ p} := by
  have h := graph_ideal_productSpecOpen_eq_span (family param).map (family q).map
    (infinityChart param) (infinityChart q)
    (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))
    (relativeFrobenius_projection p param) (infinityFrobenius p param)
    (infinityFrobenius_comp_algebraMap p param) (infinityChart_relativeFrobenius p param).symm
    (chartDoubleGenerators q) (fun hC hxy => chartDoubleGenerators_ext q hC hxy)
  refine h.trans ?_
  change Ideal.span (Set.range fun n => (infinityProductRingIso p param).inv
    (rightMap k (infinityRing param) (infinityRing q) (chartDoubleGenerators q n) -
      leftMap k (infinityRing param) (infinityRing q) (infinityFrobenius p param (chartDoubleGenerators q n)))) = _
  congr 1
  have hmap (z : infinityRing q) :
      (infinityProductRingIso p param).inv
          (rightMap k (infinityRing param) (infinityRing q) z - leftMap k (infinityRing param) (infinityRing q) (infinityFrobenius p param z)) =
        infinityProductRight p param z - infinityProductLeft p param (infinityFrobenius p param z) :=
    (infinityProductRingIso p param).inv.hom.map_sub _ _
  have hpow (z : infinityRing param) : infinityProductLeft p param (z ^ p) =
      infinityProductLeft p param z ^ p := by simp only [infinityProductLeft, map_pow]
  ext d
  constructor
  · rintro ⟨n, rfl⟩
    simp only [hmap]
    fin_cases n
    · change infinityProductRight p param (chartDoubleU q) -
        infinityProductLeft p param (infinityFrobenius p param (chartDoubleU q)) ∈ _
      rw [infinityFrobenius_doubleCoverU, hpow]
      simp
    · change infinityProductRight p param (chartDoubleV q) -
        infinityProductLeft p param (infinityFrobenius p param (chartDoubleV q)) ∈ _
      rw [infinityFrobenius_doubleCoverV, hpow]
      simp
  · intro hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · refine ⟨0, ?_⟩
      simp only [hmap]
      rw [show chartDoubleGenerators q 0 = chartDoubleU q from rfl, infinityFrobenius_doubleCoverU, hpow]
    · refine ⟨1, ?_⟩
      simp only [hmap]
      rw [show chartDoubleGenerators q 1 = chartDoubleV q from rfl, infinityFrobenius_doubleCoverV, hpow]

/-- Pullback of functions on the first infinity chart to the product of the infinity charts. -/
def infinityProductPullLeft : Γ((family param).total, infinityOpen param) ⟶
    Γ(product param q, (infinityProductOpen p param).val) :=
  (pullback.fst (family param).map (family q).map).appLE _ _
    (productSpecOpen_le_fst_preimage _ _ _ _ (chartY_projectionOf (curve param))
      (chartY_projectionOf (curve q)))

theorem infinityProductLeft_doubleCoverU :
    infinityProductLeft p param (chartDoubleU param) =
      infinityProductPullLeft p param (doubleCoverU param) := by
  have h := ConcreteCategory.congr_hom (productSpecRingIso_inv_leftMap
    (family param).map (family q).map (infinityChart param) (infinityChart q)
    (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))) (chartDoubleU param)
  exact h.trans (congrArg (infinityProductPullLeft p param).hom (chartRingIso_chartDoubleU param))

theorem infinityProductLeft_doubleCoverV :
    infinityProductLeft p param (chartDoubleV param) =
      infinityProductPullLeft p param (doubleCoverV param) := by
  have h := ConcreteCategory.congr_hom (productSpecRingIso_inv_leftMap
    (family param).map (family q).map (infinityChart param) (infinityChart q)
    (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))) (chartDoubleV param)
  exact h.trans (congrArg (infinityProductPullLeft p param).hom (chartRingIso_chartDoubleV param))

#print axioms relativeFrobeniusGraph_ideal_infinityProductOpen_doubleCover

end HartshorneC.IncidenceGraphChart
