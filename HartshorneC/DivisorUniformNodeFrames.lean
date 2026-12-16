module

public import HartshorneC.DivisorSheafEvaluation
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.BranchSheaf

universe u

/-- An invertible target of the branch class has an invertible coefficient
map at every node. -/
def targetStalkIsoOfInvertible {X : Scheme.{u}} (W : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property W] (x : X) :
    (stalkFunctor X x).obj W ≅ ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x) := by
  let e := Classical.choice (Stacks.Divisors.nonempty_stalk_linearEquiv_of_isInvertible W x)
  let c := Stacks.PullbackTensorIso.stalkRestrictEquiv (Z := X.toRingedSpace) (z := x) W
  exact (c.trans e).toModuleIso

end HartshorneC.BranchSheaf
