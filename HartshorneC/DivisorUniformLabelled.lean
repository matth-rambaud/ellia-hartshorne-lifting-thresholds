module

public import HartshorneC.IncidenceCartierRecover
public import HartshorneC.PinchBranchSurface
public import HartshorneC.PinchCurveTwist

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open HartshorneC.Configuration HartshorneC.BranchSheaf Stacks.Duality

namespace HartshorneC.LabelledSurface

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)

local instance : Mono (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal) :=
  twistedBranchInclusion_mono F.doubleUnionTwist F.leftIdeal F.leftIdeal_cartier

local instance : Mono (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal) :=
  twistedBranchInclusion_mono F.doubleUnionTwist F.rightIdeal F.rightIdeal_cartier

/-- The labelled surface admits simultaneous interpolation of the branch
pushout coefficients used to recover the two marked divisors. -/
def Interpolates : Prop :=
  ∃ (Q : ∀ n : NodeLabel ι,
    (stalkFunctor (projectiveHypersurface q) (F.nodeStalkPoint n)).obj
      (dualizingModule (surfaceMap q)) ⟶
      ModuleCat.of ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n))
        ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n))),
    Function.Surjective (pushoutEvaluation
      F.nodeStalkPoint (F.cartierFramedNode F.doubleUnionTwist) Q)

/-- Read interpolation along any family of points equal to the labelled nodes. -/
theorem interpolates_of_nodePoints
    (x : NodeLabel ι → projectiveHypersurface q) (hx : x = F.nodeStalkPoint)
    (h : ∃ (Q : ∀ n : NodeLabel ι,
      (stalkFunctor (projectiveHypersurface q) (x n)).obj (dualizingModule (surfaceMap q)) ⟶
        ModuleCat.of ((projectiveHypersurface q).presheaf.stalk (x n))
          ((projectiveHypersurface q).presheaf.stalk (x n))),
      Function.Surjective (pushoutEvaluation x
        (fun n => (congrFun hx n).symm ▸ F.cartierFramedNode F.doubleUnionTwist n) Q)) :
    F.Interpolates := by
  subst x
  exact h

end HartshorneC.LabelledSurface
