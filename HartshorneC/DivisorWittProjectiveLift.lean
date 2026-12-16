module

public import HartshorneC.DivisorWittAbstractLift
public import HartshorneC.DivisorWittEuler
public import HartshorneC.DivisorWittLineLift
public import StacksFrontier.AlgebraicGeometry.ProjTwistDegreeOneCover.Basic
public import StacksFrontier.AlgebraicGeometry.InvertibleBridge.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleDualEvaluation

/-! The abstract lift and the lift of the coordinate line bundle for the
given projective embedding. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.AlgebraicGeometry.ProjEulerSequence
open Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover Stacks.AlgebraicGeometry.ReflexiveModules

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (i : X ⟶ wittProjectiveSpace R)

/-- The coordinate module, defined by dualizing the pulled-back inverse
twist, really is invertible. -/
theorem coordinateLine_isInvertible :
    Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (coordinateLine i) := by
  have hc : DegreeOneCover (polyGrading R 3) := by
    refine top_unique ((iSup_basicOpen_X_eq_top R 3).ge.trans (iSup_le fun j => ?_))
    exact le_iSup_of_le ⟨MvPolynomial.X j, X_mem_one R 3 j⟩ le_rfl
  have hinv := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf _ hc (-1)
  have htinv : Stacks.SheafOfModules.IsInvertible (wittProjectiveSpace R).presheaf
      (wittProjectiveSpace R).ringCatIsSheaf (twistMinusOneFamily R 3 0) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hinv
  let : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (inverseCoordinateLine i) :=
    Stacks.RingedSpace.modulePullback_isInvertible_of i.toLRSHom.toShHom _ htinv
  exact Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatIsSheaf _

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (j : X ⟶ wittProjectiveSpace k)

local notation "p" => j ≫ wittProjectiveStructure k

/-- For the actual coordinate line of a smooth proper space curve, choose
one flat abstract first Witt lift and lift the line to it. -/
theorem exists_witt_lift_and_coordinate_line [Nonempty X] [IsProper p] [SmoothOfRelativeDimension 1 p] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of (FirstWitt k))) (i : X ⟶ Y),
      Flat g ∧ IsPullback i p g (Spec.map (CommRingCat.ofHom (wittTwoReduction k))) ∧
        ∃ M : Y.Modules, Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M ∧
          Nonempty ((Scheme.Modules.pullback i).obj M ≅ coordinateLine j) := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : X.IsSeparated := Stacks.HQuasiProjectiveDimensionOne.isSeparated_of_isSeparated_over_field p
  obtain ⟨Y, g, i, hg, hi⟩ := exists_abstract_witt_lift p
  exact ⟨Y, g, i, hg, hi, exists_line_lift_of_witt_fibre i hi _ (coordinateLine_isInvertible j)⟩

#print axioms exists_witt_lift_and_coordinate_line

end HartshorneC.WittCurve
