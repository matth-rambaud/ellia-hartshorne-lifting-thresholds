module

public import HartshorneC.IncidenceGraphChartInfinityMap
public import HartshorneC.IncidenceGraphChartBoundary
public import HartshorneC.IncidenceLegendreFrobenius
public import HartshorneC.OddGraphWitt

/-! Relative Frobenius and its graph on the product of the infinity charts. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
  (ChartYRing chartYX chartYZ chartYEvalZero chartY_projectionOf)
open Stacks.Frobenius
open scoped TensorProduct

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (param : k)

local notation "frob" => frobenius k p

instance infinityRing_charP : CharP (ChartYRing (curve param)) p := by
  haveI : Nontrivial (ChartYRing (curve param)) := (chartYEvalZero (curve param)).domain_nontrivial
  exact ((algebraMap k (ChartYRing (curve param))).charP_iff_charP p).mp inferInstance

/-- The coefficient map on the infinity chart is invertible when the field is perfect. -/
instance isIso_infinityMap_frobenius : IsIso (infinityMap frob param) := by
  have : IsIso (CommRingCat.ofHom frob) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr PerfectRing.bijective_frobenius
  have : IsIso (mapFamily frob param) := (isPullback_mapFamily frob param).isIso_fst_of_isIso
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (isIso_SpecMap_iff.1 (isPullback_infinityChart_mapFamily frob param).isIso_fst_of_isIso)

/-- The relative Frobenius ring map on the infinity chart. -/
def infinityFrobenius : infinityRing (frob param) ⟶ infinityRing param :=
  inv (infinityMap frob param) ≫ CommRingCat.ofHom (frobenius (infinityRing param) p)

@[reassoc (attr := simp)]
theorem infinityMap_comp_infinityFrobenius : infinityMap frob param ≫ infinityFrobenius p param =
    CommRingCat.ofHom (frobenius (infinityRing param) p) := by simp [infinityFrobenius]

@[simp]
theorem infinityFrobenius_x : infinityFrobenius p param (chartYX (curve (frob param))) =
    chartYX (curve param) ^ p := by
  rw [← infinityMap_x frob param, ← CommRingCat.comp_apply, infinityMap_comp_infinityFrobenius]
  rfl

@[simp]
theorem infinityFrobenius_z : infinityFrobenius p param (chartYZ (curve (frob param))) =
    chartYZ (curve param) ^ p := by
  rw [← infinityMap_z frob param, ← CommRingCat.comp_apply, infinityMap_comp_infinityFrobenius]
  rfl

private theorem algebraMap_comp_relativeFrobenius {A B : CommRingCat.{u}} [CharP A p]
    (iA : CommRingCat.of k ⟶ A) (iB : CommRingCat.of k ⟶ B) (g : A ⟶ B) (f : B ⟶ A)
    (hC : CommRingCat.ofHom frob ≫ iB = iA ≫ g)
    (hf : g ≫ f = CommRingCat.ofHom (frobenius A p)) : iB ≫ f = iA := by
  have : IsIso (CommRingCat.ofHom frob) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr PerfectRing.bijective_frobenius
  apply (cancel_epi (CommRingCat.ofHom frob)).mp
  calc
    CommRingCat.ofHom frob ≫ iB ≫ f = (CommRingCat.ofHom frob ≫ iB) ≫ f := (Category.assoc _ _ _).symm
    _ = iA ≫ g ≫ f := (congrArg (fun h => h ≫ f) hC).trans (Category.assoc _ _ _)
    _ = iA ≫ CommRingCat.ofHom (frobenius A p) := congrArg (iA ≫ ·) hf
    _ = _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change iA a ^ p = iA (a ^ p)
      exact (iA.hom.map_pow a p).symm

private theorem infinityMap_comp_algebraMap :
    CommRingCat.ofHom frob ≫ algMap k (infinityRing (frob param)) =
      algMap k (infinityRing param) ≫ infinityMap frob param := by
  apply Spec.map_injective
  have h (a : k) : infinityChart a ≫ (family a).map = Spec.map (algMap k (infinityRing a)) :=
    chartY_projectionOf (curve a)
  rw [Spec.map_comp, Spec.map_comp, ← h, ← h, Category.assoc, ← (isPullback_mapFamily frob param).w,
    ← Category.assoc, infinityChart_mapFamily, Category.assoc]

/-- Relative Frobenius fixes the coefficients on the base field. -/
theorem infinityFrobenius_comp_algebraMap :
    algMap k (infinityRing (frob param)) ≫ infinityFrobenius p param = algMap k (infinityRing param) :=
  algebraMap_comp_relativeFrobenius p (algMap k (infinityRing param)) (algMap k (infinityRing (frob param)))
    (infinityMap frob param) (infinityFrobenius p param) (infinityMap_comp_algebraMap p param)
    (infinityMap_comp_infinityFrobenius p param)

/-- Restrict relative Frobenius to the projective infinity charts. -/
theorem infinityChart_relativeFrobenius :
    infinityChart param ≫ relativeFrobenius p param =
      Spec.map (infinityFrobenius p param) ≫ infinityChart (frob param) := by
  apply (isPullback_absoluteFrobenius p param).hom_ext
  · rw [Category.assoc, relativeFrobenius_mapFamily, Category.assoc, infinityChart_mapFamily,
      ← Spec.map_comp_assoc, infinityMap_comp_infinityFrobenius, specMap_frobenius]
    exact (absoluteFrobenius_naturality (infinityChart param) p
      (isInCharacteristic_spec _ p) _).symm
  · have h (a : k) : infinityChart a ≫ (family a).map = Spec.map (algMap k (infinityRing a)) :=
      chartY_projectionOf (curve a)
    rw [Category.assoc, relativeFrobenius_projection, h,
      Category.assoc, h, ← Spec.map_comp, infinityFrobenius_comp_algebraMap]

/-- The open where both factors lie on their infinity charts. -/
abbrev infinityProductOpen : (product param (frob param)).affineOpens :=
  targetInfinityProductOpen param (frob param) (infinityChart param) (chartY_projectionOf (curve param))

/-- Its section ring is the tensor product of the two infinity-chart coordinate rings. -/
abbrev infinityProductRingIso : Γ(product param (frob param), (infinityProductOpen p param).val) ≅
    CommRingCat.of (infinityRing param ⊗[k] infinityRing (frob param)) :=
  targetInfinityProductRingIso param (frob param) (infinityChart param) (chartY_projectionOf (curve param))

/-- A function from the first infinity chart, read on the product chart. -/
def infinityProductLeft (a : infinityRing param) :
    Γ(product param (frob param), (infinityProductOpen p param).val) :=
  (infinityProductRingIso p param).inv (leftMap k (infinityRing param) (infinityRing (frob param)) a)

/-- A function from the second infinity chart, read on the product chart. -/
def infinityProductRight (a : infinityRing (frob param)) :
    Γ(product param (frob param), (infinityProductOpen p param).val) :=
  (infinityProductRingIso p param).inv (rightMap k (infinityRing param) (infinityRing (frob param)) a)

/-- The actual closed graph is cut out on the product of the infinity charts by the
differences of the two `X/Y` coordinates and the two `Z/Y` coordinates under Frobenius. -/
theorem relativeFrobeniusGraph_ideal_infinityProductOpen
    [IsSeparated (family (frob param)).map] :
    (relativeFrobeniusGraph p k param).ker.ideal (infinityProductOpen p param) = Ideal.span
      {infinityProductRight p param (chartYX (curve (frob param))) -
          infinityProductLeft p param (chartYX (curve param)) ^ p,
       infinityProductRight p param (chartYZ (curve (frob param))) -
          infinityProductLeft p param (chartYZ (curve param)) ^ p} := by
  have h := graph_ideal_productSpecOpen_eq_span (family param).map (family (frob param)).map
    (infinityChart param) (infinityChart (frob param))
    (chartY_projectionOf (curve param)) (chartY_projectionOf (curve (frob param)))
    (relativeFrobenius_projection p param) (infinityFrobenius p param)
    (infinityFrobenius_comp_algebraMap p param) (infinityChart_relativeFrobenius p param).symm
    (chartYGenerators (curve (frob param))) (fun hC hxy => chartYGenerators_ext (curve (frob param)) hC hxy)
  refine h.trans ?_
  change Ideal.span (Set.range fun n => (infinityProductRingIso p param).inv
    (rightMap k (infinityRing param) (infinityRing (frob param)) (chartYGenerators (curve (frob param)) n) -
      leftMap k (infinityRing param) (infinityRing (frob param)) (infinityFrobenius p param (chartYGenerators (curve (frob param)) n)))) = _
  congr 1
  have hmap (z : infinityRing (frob param)) :
      (infinityProductRingIso p param).inv
          (rightMap k (infinityRing param) (infinityRing (frob param)) z - leftMap k (infinityRing param) (infinityRing (frob param)) (infinityFrobenius p param z)) =
        infinityProductRight p param z - infinityProductLeft p param (infinityFrobenius p param z) :=
    (infinityProductRingIso p param).inv.hom.map_sub _ _
  have hpow (z : infinityRing param) : infinityProductLeft p param (z ^ p) =
      infinityProductLeft p param z ^ p := by simp only [infinityProductLeft, map_pow]
  ext d
  constructor
  · rintro ⟨n, rfl⟩
    simp only [hmap]
    fin_cases n
    · change infinityProductRight p param (chartYX (curve (frob param))) -
        infinityProductLeft p param (infinityFrobenius p param (chartYX (curve (frob param)))) ∈ _
      rw [infinityFrobenius_x, hpow]
      simp
    · change infinityProductRight p param (chartYZ (curve (frob param))) -
        infinityProductLeft p param (infinityFrobenius p param (chartYZ (curve (frob param)))) ∈ _
      rw [infinityFrobenius_z, hpow]
      simp
  · intro hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · refine ⟨0, ?_⟩
      simp only [hmap]
      rw [show chartYGenerators (curve (frob param)) 0 = chartYX (curve (frob param)) from rfl, infinityFrobenius_x, hpow]
    · refine ⟨1, ?_⟩
      simp only [hmap]
      rw [show chartYGenerators (curve (frob param)) 1 = chartYZ (curve (frob param)) from rfl, infinityFrobenius_z, hpow]

#print axioms infinityChart_relativeFrobenius
#print axioms relativeFrobeniusGraph_ideal_infinityProductOpen

end HartshorneC.IncidenceGraphChart
