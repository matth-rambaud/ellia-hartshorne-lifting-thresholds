module

public import HartshorneC.DivisorCurveRestriction
public import HartshorneC.DivisorVanishingIdealTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.AlgebraicGeometry.Duality.InvertibleTwistExt

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
open Stacks.AffineProjectionFormula
open Stacks.SheafOfModules.Invertible (tensorModuleFunctor)

namespace HartshorneC

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal

/-- For an invertible module, the kernel of restriction to a closed subscheme
is the tensor product of its ideal with that module. -/
def restrictionKernelIsoIdealTensor
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L] :
    kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L) ≅
      idealTensor (immersionIdeal i) L := by
  let l := Scheme.Modules.pullback i
  let r := Scheme.Modules.pushforward i
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let T := tensorModuleFunctor L
  let u := adj.unit.app X.unitModule
  let q := Scheme.Modules.unitToPushforwardUnit i
  let c : T.obj X.unitModule ≅ L := λ_ L
  let comp : l.obj (T.obj X.unitModule) ≅ idealTensor (l.obj X.unitModule) (l.obj L) :=
    @asIso _ _ _ _ (Stacks.RingedSpace.comparison i.toLRSHom.toShHom X.unitModule L)
      (Stacks.RingedSpace.comparison_isIso i.toLRSHom.toShHom X.unitModule L)
  let proj := immersionTensorIso i (l.obj X.unitModule) L
  let tail := comp.symm ≪≫ l.mapIso c
  let right := proj ≪≫ r.mapIso tail
  have hmap : T.map u =
      (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf)).map
        ((u, 𝟙 L) : (_, _) ⟶ (_, _)) :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_map_app X.sheaf u L).trans
      (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf u (𝟙 L)).symm
  have hnat : T.map u ≫ proj.hom = adj.homEquiv _ _ comp.hom :=
    (congrArg (fun g => g ≫ proj.hom) hmap).trans
      (closedImmersionProjectionFormulaIso_hom_natural_unit i X.unitModule L)
  have hc : comp.hom ≫ tail.hom = l.map c.hom := by simp [tail]
  have hlast : adj.homEquiv _ _ (comp.hom ≫ tail.hom) = c.hom ≫ adj.unit.app L :=
    (congrArg (adj.homEquiv _ _) hc).trans
      ((Adjunction.homEquiv_unit adj _ _ _).trans (adj.unit.naturality c.hom).symm)
  have hright : T.map u ≫ right.hom = c.hom ≫ adj.unit.app L := by
    change T.map u ≫ proj.hom ≫ r.map tail.hom = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun g => g ≫ r.map tail.hom) hnat).trans
        ((Adjunction.homEquiv_naturality_right adj _ _).symm.trans hlast))
  have hu : u ≫ (r.mapIso (Scheme.Modules.pullbackUnitIso i)).hom = q :=
    (Adjunction.homEquiv_unit adj _ _ _).symm.trans (Scheme.Modules.pullbackUnitIso_homEquiv i)
  let k₀ : kernel u ≅ immersionIdeal i :=
    kernel.mapIso u q (Iso.refl _) (r.mapIso (Scheme.Modules.pullbackUnitIso i))
      (hu.trans (Category.id_comp q).symm)
  exact (kernel.mapIso (T.map u) (adj.unit.app L) c right hright).symm ≪≫
    (PreservesKernel.iso T u).symm ≪≫ T.mapIso k₀

/-- Vanishing of the first cohomology of the twisted ideal gives surjective
restriction on the invertible module. -/
theorem surjective_pullbackGlobalSections_of_ext_one_idealTensor
    {Z X : Scheme.{u}} [HasExt.{u} X.Modules] (i : Z ⟶ X) [IsClosedImmersion i] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (hv : Subsingleton (Ext.{u} X.unitModule (idealTensor (immersionIdeal i) L) 1)) :
    Function.Surjective (pullbackGlobalSections i L) :=
  surjective_pullbackGlobalSections_of_ext_one_kernel i L
    (subsingleton_ext_of_iso_target X.unitModule (restrictionKernelIsoIdealTensor i L).symm 1 hv)

end HartshorneC
