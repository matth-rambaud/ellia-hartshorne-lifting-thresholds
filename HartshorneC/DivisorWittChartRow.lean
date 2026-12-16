module

public import HartshorneC.DivisorWittChartDifferentials
public import HartshorneC.DivisorWittFrameFunctional
public import StacksFrontier.AlgebraicGeometry.Curves.ProjectiveLineCriterion.DifferentialsDegree

/-! The two rows annihilated by each dual normal test, and the coordinate
corrections representing arbitrary local ambient tangent corrections. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.ConormalSequenceRight
open Stacks.AlgebraicGeometry.AffineDifferentials

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (j : C ⟶ wittProjectiveSpace R)
  (i : Fin 4) {W : C.Opens}

local notation "T" => dualSheaf ((Scheme.Modules.pullback j).obj (eulerCotangent R))

/-- The linear functional on tangent sections described by a fixed
cotangent section. -/
def evalTangentAt (a : Γ((Scheme.Modules.pullback j).obj (eulerCotangent R), W)) :
    Γ(T, W) →ₗ[Γ(C, W)] Γ(C, W) where
  toFun s := evalAt _ s a
  map_add' s t := evalAt_add _ s t a
  map_smul' r s := evalAt_smul _ r s a

/-- In a chosen frame, evaluating a homogeneous row in the normalized
chart differentiates the quotient by its pivot. -/
theorem evalAt_projectedTangentDiscrepancy (hw : W ≤ j ⁻¹ᵁ wittCoordinateOpen R i)
    (ℓ : Γ(coordinateLine j, W)) (v : Fin 4 → Γ(C, W)) (k : Fin 4) :
    evalAt ((Scheme.Modules.pullback j).obj (eulerCotangent R))
      (projectedDiscrepancy (coordinateTangentProjection j) ℓ v)
      (pullbackRatioDifferential j i hw k) =
        (v k - pullbackRatio j i hw k * v i) *
          evalAt (inverseCoordinateLine j) ℓ (pullbackInvCoordinate j i hw) := by
  let L := evalTangentAt j (pullbackRatioDifferential j i hw k)
  change L (∑ l, (coordinateTangentProjection j l).app W (v l • ℓ)) = _
  rw [map_sum]
  let a := evalAt (inverseCoordinateLine j) ℓ (pullbackInvCoordinate j i hw)
  let r := pullbackRatio j i hw k
  have he (l : Fin 4) : L ((coordinateTangentProjection j l).app W (v l • ℓ)) =
      (if l = k then v k * a else 0) - (if l = i then r * v i * a else 0) := by
    change evalAt _ ((coordinateTangentProjection j l).app W (v l • ℓ)) _ = _
    rw [evalAt_coordinateTangentProjection j i hw, evalAt_smul]
    change ((if l = k then 1 else 0) - (if l = i then r else 0)) * (v l * a) = _
    split_ifs <;> (try subst l) <;> (try subst k) <;> ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change v k * a - r * v i * a = (v k - r * v i) * a
  rw [sub_mul]

/-- The distinguished coordinate row in any frame has a unit pivot,
and its normalized coordinates are the pullbacks of the chart ratios. -/
theorem coordinateRow_of_frame (hw : W ≤ j ⁻¹ᵁ wittCoordinateOpen R i)
    (ℓ : Γ(coordinateLine j, W)) (f : Fin 4 → Γ(C, W))
    (hf : ∀ l, restrictSection (le_top : W ≤ ⊤) (coordinateSection j l) = f l • ℓ) :
    let a := evalAt (inverseCoordinateLine j) ℓ (pullbackInvCoordinate j i hw)
    f i * a = 1 ∧ ∀ l, f l = f i * pullbackRatio j i hw l := by
  intro a
  have he (l : Fin 4) : f l * a = pullbackRatio j i hw l := by
    have hh := evalAt_coordinateSection j i hw l
    rw [hf, evalAt_smul] at hh
    exact hh
  have hi : pullbackRatio j i hw i = 1 := by
    change (j.appLE (wittCoordinateOpen R i) W hw).hom (chartFracSection R 3 i i) = _
    rw [chartFracSection_self, map_one]
  have hu : f i * a = 1 := (he i).trans hi
  refine ⟨hu, fun l => ?_⟩
  rw [← he, mul_left_comm, hu, mul_one]

/-- A tangent correction is represented by a homogeneous correction in
the given frame, with zero component at the pivot. -/
theorem exists_homogeneous_coordinate_correction (hw : W ≤ j ⁻¹ᵁ wittCoordinateOpen R i)
    (ℓ : Γ(coordinateLine j, W)) (f : Fin 4 → Γ(C, W))
    (hf : ∀ l, restrictSection (le_top : W ≤ ⊤) (coordinateSection j l) = f l • ℓ)
    (s : Γ(T, W)) :
    ∃ c : Fin 4 → Γ(C, W), c i = 0 ∧
      projectedDiscrepancy (coordinateTangentProjection j) ℓ c = s := by
  have hu := (coordinateRow_of_frame j i hw ℓ f hf).1
  let c (l : Fin 4) := f i * evalAt ((Scheme.Modules.pullback j).obj (eulerCotangent R)) s
    (pullbackRatioDifferential j i hw l)
  have hc : c i = 0 := by
    have h : pullbackRatioDifferential j i hw i = 0 := by
      unfold pullbackRatioDifferential
      rw [chartFracSection_self]
      let p := wittProjectiveStructure R
      let d := Scheme.Hom.universalRelativeDerivation p
      have hd : d.d (1 : Γ(wittProjectiveSpace R, wittCoordinateOpen R i)) = 0 := by
        rw [← map_one (p.appLE ⊤ (wittCoordinateOpen R i) le_top).hom]
        exact d_appLE_eq_zero _ _ d _ _ le_top _
      rw [hd, map_zero]
    change f i * evalAt _ s _ = _
    have hzero : evalAt ((Scheme.Modules.pullback j).obj (eulerCotangent R)) s 0 = 0 :=
      (s.app (op (Over.mk (𝟙 W)))).hom.map_zero
    rw [h, hzero, mul_zero]
  refine ⟨c, hc, ext_tangent_of_ratios i j hw fun k => ?_⟩
  rw [evalAt_projectedTangentDiscrepancy, hc, mul_zero, sub_zero]
  change (f i * _) * _ = _
  rw [mul_right_comm, hu, one_mul]

variable [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure R)]

local notation "p" => j ≫ wittProjectiveStructure R
local notation "N" => (normalSequence j (wittProjectiveStructure R)).X₃
local notation "Ω" => Scheme.Hom.relativeDifferentials p

/-- Differentiating the homogeneous coordinate row gives the image of the
parameter vector field under the tangent inclusion. -/
theorem derivativeRow_is_tangent (hw : W ≤ j ⁻¹ᵁ wittCoordinateOpen R i)
    (ℓ : Γ(coordinateLine j, W)) (f : Fin 4 → Γ(C, W))
    (hf : ∀ l, restrictSection (le_top : W ≤ ⊤) (coordinateSection j l) = f l • ℓ)
    (E : Γ(Ω, W) ≃ₗ[Γ(C, W)] Γ(C, W))
    (s : Γ(dualSheaf Ω, W)) (hs : ∀ a : Γ(Ω, W), evalAt Ω s a = E a) :
    projectedDiscrepancy (coordinateTangentProjection j) ℓ (dRow (differentialCoefficient p E) f) =
      (normalSequence j (wittProjectiveStructure R)).f.app W s := by
  have ⟨hu, hratio⟩ := coordinateRow_of_frame j i hw ℓ f hf
  apply ext_tangent_of_ratios i j hw
  intro k
  rw [evalAt_projectedTangentDiscrepancy, evalAt_tangent_inclusion, hs]
  let D := differentialCoefficient p E
  let a := evalAt (inverseCoordinateLine j) ℓ (pullbackInvCoordinate j i hw)
  let r := pullbackRatio j i hw k
  change (D (f k) - r * D (f i)) * a = D r
  calc
    _ = (f i * D r) * a := by
      have hd := (congrArg D (hratio k)).trans (differentialCoefficient_leibniz p E (f i) r)
      rw [hd]
      ring
    _ = D r := by rw [mul_right_comm, hu, one_mul]

/-- A differential-valued normal test annihilates the coordinate row and
the coordinate row differentiated in the actual differential frame. -/
theorem coordinateTest_annihilators (hw : W ≤ j ⁻¹ᵁ wittCoordinateOpen R i)
    (hW : IsAffineOpen W) [SmoothOfRelativeDimension 1 p]
    (ℓ : Γ(coordinateLine j, W)) (f : Fin 4 → Γ(C, W))
    (hf : ∀ l, restrictSection (le_top : W ≤ ⊤) (coordinateSection j l) = f l • ℓ)
    (E : Γ(Ω, W) ≃ₗ[Γ(C, W)] Γ(C, W)) (z : Γ(C, W))
    (hz : differentialCoefficient p E z = 1)
    (t : N ⟶ Ω) (g : Fin 4 → Γ(C, W))
    (hg : ∀ l, (coordinateNormalProjection j l ≫ t).app W ℓ =
      g l • (Scheme.Hom.universalRelativeDerivation p).d z) :
    dot f g = 0 ∧ dot (dRow (differentialCoefficient p E) f) g = 0 := by
  let dz := (Scheme.Hom.universalRelativeDerivation p).d z
  have hinj (r : Γ(C, W)) (hr : r • dz = 0) : r = 0 := by
    have h := congrArg E hr
    rw [map_smul, map_zero, show E dz = 1 from hz, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨hinj _ (dot_coordinate_normal_test j t (pulledUnitFunctional j W) ℓ dz f g
    (fun l => (coordinateSection_restrict j l).symm.trans (hf l)) hg), ?_⟩
  obtain ⟨s, hs⟩ := exists_frameFunctional_of_linearEquiv hW E
  let D := differentialCoefficient p E
  let Nseq := normalSequence j (wittProjectiveStructure R)
  have ht := derivativeRow_is_tangent j i hw ℓ f hf E s hs
  have hz' : projectedDiscrepancy (coordinateNormalProjection j) ℓ (dRow D f) = 0 := by
    have hsum : projectedDiscrepancy (coordinateNormalProjection j) ℓ (dRow D f) =
        Nseq.g.app W (projectedDiscrepancy (coordinateTangentProjection j) ℓ (dRow D f)) := by
      simp only [projectedDiscrepancy, map_sum]
      rfl
    rw [hsum, ht]
    exact congrArg (fun m : Nseq.X₁ ⟶ Nseq.X₃ => m.app W s) Nseq.zero
  rw [dot_comm]
  apply hinj
  have h := projectedDiscrepancy_app (coordinateNormalProjection j) t ℓ dz (dRow D f) g hg
  rw [hz', map_zero] at h
  exact h.symm

#print axioms exists_homogeneous_coordinate_correction
#print axioms coordinateTest_annihilators

end HartshorneC.WittCurve
