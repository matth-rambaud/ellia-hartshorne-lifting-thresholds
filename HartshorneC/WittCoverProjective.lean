module

public import HartshorneC.WittCover
public import HartshorneC.DivisorWittProjectiveBase
public import HartshorneC.DivisorWittChartAlgebra
public import HartshorneC.DivisorWittChartBridge
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.CechCharts

/-! Standard affine charts and their coordinate ratios are preserved by coefficient change. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjBaseChange Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ProjEulerSequence

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

variable (R : Type u) [CommRing R]

theorem wittCoordinateOpen_isAffine (a : Fin 4) : IsAffineOpen (wittCoordinateOpen R a) :=
  AlgebraicGeometry.Proj.isAffineOpen_basicOpen _ _ (X_mem_one R 3 a) Nat.one_pos

instance wittProjectiveSpace_compactSpace : CompactSpace (wittProjectiveSpace R) := by
  have := Stacks.ProjectiveCohomology.compactSpace_projectiveSpaceOverRing 3 (.of R)
  exact (Scheme.homeoOfIso (polynomialComparison R 3).iso).compactSpace

instance wittProjectiveSpace_isSeparated : (wittProjectiveSpace R).IsSeparated := by
  let e := (polynomialComparison R 3).iso.inv
  have := Stacks.ProjectiveCohomology.isSeparated_projectiveSpaceOver 3 (Spec (.of R))
  refine ⟨?_⟩
  rw [← terminal.comp_from e]
  infer_instance

abbrev wittIntegralProjection : wittProjectiveSpace R ⟶ wittProjectiveSpace (ULift.{u} ℤ) :=
  coordinateProjMap R 3 (integralGradedHom R 3) (mapDomain_integralGradedHom_eq_top R 3)

@[simp] theorem wittIntegralProjection_preimage_coordinateOpen (a : Fin 4) :
    wittIntegralProjection R ⁻¹ᵁ wittCoordinateOpen (ULift.{u} ℤ) a = wittCoordinateOpen R a :=
  Stacks.ProjectiveSpaceChartRatio.coordinateProjMap_preimage_basicOpen R 3 a

variable {R} {B : Type u} [CommRing B]

@[reassoc] theorem wittProjectiveMap_comp_integralProjection (f : R →+* B) :
    wittProjectiveMap f ≫ wittIntegralProjection R = wittIntegralProjection B := by
  have h (A : Type u) [CommRing A] :
      (polynomialComparison A 3).iso.hom ≫ wittIntegralProjection A =
        projectiveSpaceOver.toIntegralAtUniverse 3 (Spec (.of A)) :=
    (polynomialComparison A 3).toIntegral
  have hs : projectiveSpaceOverRingMap 3 (CommRingCat.ofHom f) ≫
      projectiveSpaceOver.toIntegralAtUniverse 3 (Spec (.of R)) =
        projectiveSpaceOver.toIntegralAtUniverse 3 (Spec (.of B)) :=
    projectiveSpaceOverMap_snd 3 (Spec.map (CommRingCat.ofHom f))
  rw [wittProjectiveMap, Category.assoc, Category.assoc, h, hs,
    ← h B, (polynomialComparison B 3).iso.inv_hom_id_assoc]

@[simp] theorem wittProjectiveMap_preimage_coordinateOpen (f : R →+* B) (a : Fin 4) :
    wittProjectiveMap f ⁻¹ᵁ wittCoordinateOpen R a = wittCoordinateOpen B a := by
  rw [← wittIntegralProjection_preimage_coordinateOpen R a, ← Scheme.Hom.comp_preimage,
    wittProjectiveMap_comp_integralProjection, wittIntegralProjection_preimage_coordinateOpen]

theorem wittIntegralProjection_appLE_chartFrac (a j : Fin 4) :
    (wittIntegralProjection R).appLE (wittCoordinateOpen (ULift.{u} ℤ) a)
      (wittCoordinateOpen R a) (wittIntegralProjection_preimage_coordinateOpen R a).ge
      (chartFracSection (ULift.{u} ℤ) 3 a j) = chartFracSection R 3 a j := by
  rw [chartFracSection_eq_awayToSection, chartFracSection_eq_awayToSection]
  exact (Stacks.ProjectiveSpaceChartRatio.appLE_awayToSection_coordinateProjMap R 3 a
    (wittIntegralProjection_preimage_coordinateOpen R a).ge
    (Stacks.ProjectiveSpaceChartRatio.coordFracAt (ULift.{u} ℤ) 3 a j)).trans
      (congrArg (AlgebraicGeometry.Proj.awayToSection (polyGrading R 3) (MvPolynomial.X a)).hom
        (Stacks.ProjectiveSpaceChartRatio.chartBaseChange_coordFracAt R 3 a j))

theorem wittProjectiveMap_appLE_chartFrac (f : R →+* B) (a j : Fin 4) :
    (wittProjectiveMap f).appLE (wittCoordinateOpen R a) (wittCoordinateOpen B a)
      (wittProjectiveMap_preimage_coordinateOpen f a).ge (chartFracSection R 3 a j) =
        chartFracSection B 3 a j := by
  rw [← wittIntegralProjection_appLE_chartFrac (R := R) a j,
    ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE,
    Stacks.TwistPullbackPinned.appLE_congr_hom (wittProjectiveMap_comp_integralProjection f)]
  exact wittIntegralProjection_appLE_chartFrac (R := B) a j

#print axioms wittProjectiveMap_preimage_coordinateOpen
#print axioms wittProjectiveMap_appLE_chartFrac

end HartshorneC.WittCurve
