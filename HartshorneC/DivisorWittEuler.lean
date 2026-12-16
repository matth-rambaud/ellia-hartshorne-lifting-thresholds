module

public import HartshorneC.DivisorWittNormal
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.Basic
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

/-! The projections of the four homogeneous coordinate directions to the
ambient tangent and normal sheaves of a smooth space curve. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.ConormalSequenceRight
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ProjTrivialization

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

/-- The projective space underlying the coefficient chart construction. -/
abbrev wittProjectiveSpace : Scheme.{u} := Proj (polyGrading R 3)

/-- The structural morphism to the coefficient ring. -/
abbrev wittProjectiveStructure : wittProjectiveSpace R ⟶ Spec (.of R) :=
  projToSpecCoeff R 3

instance projectiveStructureSmooth : Smooth (wittProjectiveStructure R) :=
  smooth_projToSpecCoeff R 3

variable {R} {Z : Scheme.{u}} (i : Z ⟶ wittProjectiveSpace R)

abbrev inverseCoordinateLine : Z.Modules :=
  (Scheme.Modules.pullback i).obj
    (twistMinusOneFamily R 3 0 : (wittProjectiveSpace R).Modules)

/-- The coordinate line pulled back to a space curve, as the dual of the
pulled back negative twisting sheaf. -/
def coordinateLine : Z.Modules :=
  dualSheaf (inverseCoordinateLine i)

variable (R)

abbrev eulerCotangent : (wittProjectiveSpace R).Modules :=
  projDifferentials R 3

abbrev eulerMiddle : (wittProjectiveSpace R).Modules :=
  twistMinusOneSum R 3

abbrev eulerQuotient : (wittProjectiveSpace R).Modules :=
  SheafOfModules.unit (projRingSheaf (polyGrading R 3))

abbrev eulerInc : eulerCotangent R ⟶ eulerMiddle R :=
  eulerFirstArrow R 3

abbrev eulerOut : eulerMiddle R ⟶ eulerQuotient R :=
  eulerSurjection R 3

private theorem eulerInc_comp_eulerOut : eulerInc R ≫ eulerOut R = 0 :=
  eulerFirstArrow_comp_eulerSurjection R 3

abbrev eulerProj (j : Fin 4) :
    eulerMiddle R ⟶ (twistMinusOneFamily R 3 j : (wittProjectiveSpace R).Modules) :=
  biproduct.π (twistMinusOneFamily R 3) j

variable {R}

/-- The Euler map of the homogeneous coordinate directions, pulled back
to the immersed scheme and dualized. -/
def tangentFromCoordinates :
    dualSheaf ((Scheme.Modules.pullback i).obj (eulerMiddle R)) ⟶
      dualSheaf ((Scheme.Modules.pullback i).obj (eulerCotangent R)) :=
  dualMap ((Scheme.Modules.pullback i).map (eulerInc R))

/-- The homogeneous scale direction maps to zero under the tangent Euler
map. This is the dual and pullback of Euler's identity. -/
theorem tangentFromCoordinates_annihilates_scale :
    dualMap ((Scheme.Modules.pullback i).map (eulerOut R)) ≫ tangentFromCoordinates i = 0 := by
  rw [tangentFromCoordinates, ← dualMap_comp, ← Functor.map_comp, eulerInc_comp_eulerOut, Functor.map_zero]
  apply hom_ext_dualSheaf
  intro U t W x
  rw [dualPairing_dualMap]
  change (t.app (Opposite.op W)).hom 0 = 0
  exact map_zero _

/-- The contribution of one coordinate section to an ambient tangent
discrepancy. -/
def coordinateTangentProjection (j : Fin 4) :
    coordinateLine i ⟶ dualSheaf ((Scheme.Modules.pullback i).obj (eulerCotangent R)) :=
  dualMap ((Scheme.Modules.pullback i).map (eulerProj R j)) ≫ tangentFromCoordinates i

variable [IsImmersion i] [Smooth (i ≫ wittProjectiveStructure R)]

/-- The coordinate projections used by the normal Čech discrepancy. -/
def coordinateNormalProjection (j : Fin 4) :
    coordinateLine i ⟶ (normalSequence i (wittProjectiveStructure R)).X₃ :=
  coordinateTangentProjection i j ≫ (normalSequence i (wittProjectiveStructure R)).g

/-- Quotienting the tangent Euler map by the source tangent sheaf still
annihilates the homogeneous scale direction. -/
theorem normalFromCoordinates_annihilates_scale :
    dualMap ((Scheme.Modules.pullback i).map (eulerOut R)) ≫ tangentFromCoordinates i ≫
      (normalSequence i (wittProjectiveStructure R)).g = 0 :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (normalSequence i (wittProjectiveStructure R)).g)
      (tangentFromCoordinates_annihilates_scale i)).trans zero_comp)

#print axioms coordinateNormalProjection
#print axioms normalFromCoordinates_annihilates_scale

end HartshorneC.WittCurve
