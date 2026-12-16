module

public import HartshorneC.DivisorUniformHomRestriction
public import HartshorneC.DivisorUniformRelativeInterpolation
public import HartshorneC.DivisorSheafEvaluation
public import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf negativeTwist)
open Stacks.SheafOfModules.Invertible (tensorModuleFunctor)
open Stacks.AlgebraicGeometry.IdealOfClosedSubscheme (pullbackGlobalSections_naturality)

namespace HartshorneC

universe u

/-- Surjectivity of restriction is unchanged by replacing the module by an
isomorphic module. -/
theorem surjective_pullbackGlobalSections_of_moduleIso {X Z : Scheme.{u}} (j : Z ⟶ X)
    {F G : X.Modules} (e : F ≅ G) (h : Function.Surjective (pullbackGlobalSections j G)) :
    Function.Surjective (pullbackGlobalSections j F) := by
  let P := Scheme.Modules.pullback j
  intro t
  obtain ⟨s, hs⟩ := h ((P.map e.hom).app ⊤ t)
  refine ⟨e.inv.app ⊤ s, (pullbackGlobalSections_naturality j e.inv s).trans ?_⟩
  refine (congrArg (fun z => (P.map e.inv).app ⊤ z) hs).trans ?_
  exact congrArg (fun (v : P.obj F ⟶ P.obj F) => v.app ⊤ t) (P.mapIso e).hom_inv_id

namespace BranchSheaf

/-- For the branch extension with intersection `𝒪(Y)`, surjectivity of
restriction of `ω(-Y)` gives lifting of every morphism of the two bundles
on the node subscheme. -/
theorem surjective_pullback_branchHom_of_surjective_negativeTwist
    {X Z : Scheme.{u}} (j : Z ⟶ X) {A B M W : X.Modules} {a : A ⟶ M} {b : B ⟶ M}
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : pullback a b ≅ invertibleSheaf D) {V : X.Modules} (eW : W ≅ V)
    (h : Function.Surjective (pullbackGlobalSections j (idealTensor (immersionIdeal D.subschemeι) V))) :
    Function.Surjective (fun t : pullback a b ⟶ W => (Scheme.Modules.pullback j).map t) := by
  let L : X.Modules := negativeTwist D
  let : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L :=
    inferInstanceAs (IsEffectiveCartierDivisor D)
  let T := tensorModuleFunctor L
  let c : idealTensor (pullback a b) L ≅ X.unitModule := T.mapIso e ≪≫ Stacks.Divisors.invertibleSheafPairing D
  let swap : idealTensor V L ≅ idealTensor L V :=
    Stacks.SheafOfModules.tensorSheafBraiding X.sheaf.obj X.ringCatSheaf.property V L
  let e' : idealTensor W L ≅ idealTensor (immersionIdeal D.subschemeι) V := T.mapIso eW ≪≫ swap
  exact surjective_pullback_hom_of_surjective_inverseTensor j (pullback a b) W L c
    (surjective_pullbackGlobalSections_of_moduleIso j e' h)

end BranchSheaf
end HartshorneC
