module

public import HartshorneC.IncidenceCartierFrameLocal
public import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.Trivialization
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerConstraints
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafStalkMaps

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Stacks.Divisors

namespace HartshorneC.BranchSheaf

universe u

variable {X : Scheme.{u}}

abbrev branchTensor (M N : X.Modules) : X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj M).obj N

abbrev twistedBranchModule (M : X.Modules) (I : X.IdealSheafData) : X.Modules :=
  branchTensor M (idealBranchModule I)

def branchTensorUnitIso (M : X.Modules) : branchTensor M X.unitModule ≅ M :=
  Stacks.SheafOfModules.tensorLeftFunctorObjUnitIso X.sheaf.obj X.ringCatSheaf.property M

def twistedBranchInclusion (M : X.Modules) (I : X.IdealSheafData) : twistedBranchModule M I ⟶ M :=
  SheafOfModules.TensorStalkMaps.tensorHom (Osharp := X.sheaf) (𝟙 M) (idealBranchInclusion I) ≫
    (branchTensorUnitIso M).hom

theorem nonempty_invertibleStalkFrame (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M] (p : X) :
    Nonempty (M.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p) := by
  obtain ⟨U, hp, t, ht⟩ := isTrivializedNear_of_isInvertible M p
  exact ⟨(LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (X.presheaf.stalk p) (M.presheaf.stalk p) (M.presheaf.germ U p hp t))
    (ht p hp)).symm⟩

/-- In a frame of the first factor, a tensor stalk is the stalk of the
second factor. -/
def branchTensorFrame (p : X) (M N : X.Modules)
    (e : M.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p) :
    (stalkFunctor X p).obj (branchTensor M N) ≅ (stalkFunctor X p).obj N := by
  let R := X.presheaf.stalk p
  let T : (branchTensor M N).presheaf.stalk p ≃ₗ[R]
      (M.presheaf.stalk p) ⊗[R] (N.presheaf.stalk p) :=
    PresheafOfModules.tensorSheafStalkEquiv X.sheaf M N p
  let C : (M.presheaf.stalk p) ⊗[R] (N.presheaf.stalk p) ≃ₗ[R]
      R ⊗[R] (N.presheaf.stalk p) := TensorProduct.congr e (LinearEquiv.refl R _)
  let L := TensorProduct.lid R (N.presheaf.stalk p)
  exact stalkFunctorPresheafIso p (branchTensor M N) ≪≫
    ((T.trans C).trans L).toModuleIso ≪≫ (stalkFunctorPresheafIso p N).symm

private theorem collapse_tensor_map
    {R A B C : Type u} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (e : A ≃ₗ[R] R) (f : B →ₗ[R] C) (v : A ⊗[R] B) :
    TensorProduct.lid R C (TensorProduct.congr e (LinearEquiv.refl R C)
      (TensorProduct.map (LinearMap.id : A →ₗ[R] A) f v)) =
    f (TensorProduct.lid R B (TensorProduct.congr e (LinearEquiv.refl R B) v)) := by
  induction v using TensorProduct.inductionOn with
  | tmul a b => simp
  | add v w hv hw => simp only [map_add, hv, hw]

set_option backward.isDefEq.respectTransparency false in
theorem branchTensorFrame_natural (p : X) {M N P : X.Modules}
    (e : M.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p) (j : N ⟶ P) :
    (stalkFunctor X p).map (SheafOfModules.TensorStalkMaps.tensorHom (Osharp := X.sheaf) (𝟙 M) j) ≫
        (branchTensorFrame p M P e).hom =
      (branchTensorFrame p M N e).hom ≫ (stalkFunctor X p).map j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let R := X.presheaf.stalk p
  let f := PresheafOfModules.stalkMapL p j.val
  let F := SheafOfModules.TensorStalkMaps.tensorHom (Osharp := X.sheaf) (𝟙 M) j
  let v := PresheafOfModules.tensorSheafStalkEquiv X.sheaf M N p z
  change TensorProduct.lid R _ (TensorProduct.congr e (LinearEquiv.refl R _)
    (PresheafOfModules.tensorSheafStalkEquiv X.sheaf M P p
      (PresheafOfModules.stalkMapL p F.val z))) =
      f (TensorProduct.lid R _ (TensorProduct.congr e (LinearEquiv.refl R _) v))
  rw [SheafOfModules.TensorStalkMaps.tensorSheafStalkEquiv_stalkMapL_tensorHom]
  have hid : PresheafOfModules.stalkMapL p (𝟙 M : M ⟶ M).val =
      (LinearMap.id : M.presheaf.stalk p →ₗ[R] M.presheaf.stalk p) := by
    ext t
    change (stalkFunctor X p).map (𝟙 M) t = t
    exact congrArg (fun j : (stalkFunctor X p).obj M ⟶ (stalkFunctor X p).obj M => j t)
      ((stalkFunctor X p).map_id M)
  rw [hid]
  exact collapse_tensor_map e f v

def twistedBranchAmbientFrame (p : X) (M : X.Modules)
    (e : M.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p) :
    (stalkFunctor X p).obj M ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p) :=
  (stalkFunctor X p).mapIso (branchTensorUnitIso M).symm ≪≫
    branchTensorFrame p M X.unitModule e ≪≫ structureSheafStalkFrame p

set_option backward.isDefEq.respectTransparency false in
/-- Twisting both branch maps leaves their local equations unchanged,
with a single common frame on the ambient invertible module. -/
theorem exists_twistedBranchStalk_frame (p : X) (M : X.Modules) (I : X.IdealSheafData)
    (e : M.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p)
    {a : X.presheaf.stalk p} (ha : IsRegular a) (hgen : IdealSheafData.stalk I p = Ideal.span {a}) :
    ∃ B : (stalkFunctor X p).obj (twistedBranchModule M I) ≅
      ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p),
      (stalkFunctor X p).map (twistedBranchInclusion M I) ≫
          (twistedBranchAmbientFrame p M e).hom =
        B.hom ≫ koszulCoefficient a := by
  obtain ⟨E, hE⟩ := exists_idealBranchStalk_frame p I a ha hgen
  refine ⟨branchTensorFrame p M (idealBranchModule I) e ≪≫ E, ?_⟩
  simp only [twistedBranchAmbientFrame, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  have hunit : twistedBranchInclusion M I ≫ (branchTensorUnitIso M).inv =
      SheafOfModules.TensorStalkMaps.tensorHom (Osharp := X.sheaf) (𝟙 M) (idealBranchInclusion I) := by
    change (_ ≫ (branchTensorUnitIso M).hom) ≫ (branchTensorUnitIso M).inv = _
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Functor.map_comp_assoc, hunit, ← Category.assoc, branchTensorFrame_natural, Category.assoc, hE]

end HartshorneC.BranchSheaf
