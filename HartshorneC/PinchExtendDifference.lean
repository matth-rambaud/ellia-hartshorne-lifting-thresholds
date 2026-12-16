module

public import HartshorneC.PinchCurveBaseChange
public import HartshorneC.DivisorCurveBaseChange
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

universe u

/-- Flat pullback commutes with the ideal module of a closed subscheme. -/
def negativeTwist_flatPullbackIso {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g]
    (I : X.IdealSheafData) :
    (Scheme.Modules.pullback g).obj (negativeTwist I) ≅ negativeTwist (I.comap g) :=
  (Scheme.Modules.pullback g).mapIso (Stacks.ClosedSubscheme.unitSubmoduleIsoKernel I).symm ≪≫
    Stacks.ClosedSubscheme.pullbackIdealFlatIso g I ≪≫
      Stacks.ClosedSubscheme.unitSubmoduleIsoKernel (I.comap g)

/-- The difference twist of two divisors is preserved by flat base change. -/
def differenceTwist_flatPullbackIso {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g]
    (I J : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I) :
    (Scheme.Modules.pullback g).obj (differenceTwist I J) ≅ differenceTwist (I.comap g) (J.comap g) := by
  have := isPullbackDefined_of_flat g I hI
  exact Stacks.RelativeVeryAmple.pullbackTensorModulesIso g _ _ ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso Y (invertibleSheafPullbackIso g I)
      (negativeTwist_flatPullbackIso g J)

#print axioms differenceTwist_flatPullbackIso

end HartshorneC
