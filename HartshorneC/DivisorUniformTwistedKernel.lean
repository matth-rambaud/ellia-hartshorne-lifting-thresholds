module

public import HartshorneC.DivisorUniformField

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.AffineProjectionFormula
open Stacks.SheafOfModules.Invertible (tensorModuleFunctor)
open Stacks.ProjectiveCohomology (polyGrading projModelMap)
open Stacks.ProjectiveSpace.SerreVanishing (adjoin_one_polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules twistingSheaf
  algebraicGeometry_isInvertible_twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The restriction kernel commutes with tensoring by an invertible module. -/
def restrictionKernel_tensorIso {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (F L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L] :
    kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (idealTensor F L)) ≅
      idealTensor (kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F)) L := by
  let l := Scheme.Modules.pullback i
  let r := Scheme.Modules.pushforward i
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let T := tensorModuleFunctor L
  let u := adj.unit.app F
  let comp : l.obj (T.obj F) ≅ idealTensor (l.obj F) (l.obj L) :=
    @asIso _ _ _ _ (Stacks.RingedSpace.comparison i.toLRSHom.toShHom F L)
      (Stacks.RingedSpace.comparison_isIso i.toLRSHom.toShHom F L)
  let proj := immersionTensorIso i (l.obj F) L
  let right := proj ≪≫ r.mapIso comp.symm
  have hmap : T.map u =
      (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf)).map
        ((u, 𝟙 L) : (_, _) ⟶ (_, _)) :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_map_app X.sheaf u L).trans
      (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf u (𝟙 L)).symm
  have hnat : T.map u ≫ proj.hom = adj.homEquiv _ _ comp.hom :=
    (congrArg (fun g => g ≫ proj.hom) hmap).trans
      (closedImmersionProjectionFormulaIso_hom_natural_unit i F L)
  have hright : T.map u ≫ right.hom = 𝟙 (T.obj F) ≫ adj.unit.app (T.obj F) := by
    change T.map u ≫ proj.hom ≫ r.map comp.inv = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun g => g ≫ r.map comp.inv) hnat).trans
        ((Adjunction.homEquiv_naturality_right adj _ _).symm.trans
          ((congrArg (adj.homEquiv _ _) comp.hom_inv_id).trans
            ((Adjunction.homEquiv_unit adj _ _ _).trans
              ((congrArg (fun t => adj.unit.app (T.obj F) ≫ t) (r.map_id _)).trans
                ((Category.comp_id _).trans (Category.id_comp _).symm))))))
  exact (kernel.mapIso (T.map u) (adj.unit.app (T.obj F)) (Iso.refl _) right hright).symm ≪≫
    (PreservesKernel.iso T u).symm

end HartshorneC
