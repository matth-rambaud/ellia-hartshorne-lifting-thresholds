module

public import HartshorneC.DivisorCurveAmbient
public import HartshorneC.DivisorVanishingIdealTransport
public import StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.Immersion
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSubmoduleFlatPullback
public import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffinePositiveDegree
public import StacksFrontier.AlgebraicGeometry.Modules.ClosedSubschemeQuotient

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.Cohomology.AffineBase
open Stacks.AlgebraicGeometry.SectionsBaseChange (baseExtendScalars baseRestrictScalars)

namespace HartshorneC

universe u

/-- Cohomology vanishing of a quasi-coherent module survives flat base change
of a separated quasi-compact scheme over an affine base. -/
theorem subsingleton_ext_unit_of_flat_baseChange
    {S T X Y : Scheme.{u}} [IsAffine S] [IsAffine T]
    [HasExt.{u} X.Modules] [HasExt.{u} Y.Modules]
    {q : T ⟶ S} [Flat q] {p : X ⟶ S} [IsSeparated p] [QuasiCompact p]
    {a : Y ⟶ X} {p' : Y ⟶ T} (h : IsPullback a p' p q)
    (F : X.Modules) [F.IsQuasicoherent] (j : ℕ)
    (hv : Subsingleton (Ext.{u} X.unitModule F j)) :
    Subsingleton (Ext.{u} Y.unitModule ((Scheme.Modules.pullback a).obj F) j) := by
  have hx := (subsingleton_ext_unit_iff_isZero_derived_sections X F j).mp hv
  obtain ⟨e⟩ := nonempty_cohomologyBaseChangeIso h F j
  have hy := ModuleCat.isZero_iff_subsingleton.mp
    (((baseRestrictScalars p ⋙ baseExtendScalars q).map_isZero hx).of_iso e.symm)
  exact (subsingleton_ext_unit_iff_isZero_derived_sections Y _ j).mpr
    (ModuleCat.isZero_iff_subsingleton.mpr hy)

/-- Identify the categorical ideal of an immersion with the ideal as a
submodule of the structure sheaf. -/
def immersionIdealIsoUnitSubmodule {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    immersionIdeal i ≅ (i.ker.unitSubmodule.toSheafOfModules : X.Modules) :=
  immersionIdealIsoOfKernelEq i i.ker.subschemeι i.ker.ker_subschemeι.symm ≪≫
    (Stacks.ClosedSubscheme.unitSubmoduleIsoKernel i.ker).symm

/-- The ideal module of a closed immersion pulls back to the ideal module
of its flat base change. -/
def immersionIdealFlatBaseChangeIso
    {Z X Z' X' : Scheme.{u}} {i : Z ⟶ X} [IsClosedImmersion i]
    {a : X' ⟶ X} [Flat a] {i' : Z' ⟶ X'} [IsClosedImmersion i']
    {b : Z' ⟶ Z} (h : IsPullback b i' i a) :
    (Scheme.Modules.pullback a).obj (immersionIdeal i) ≅ immersionIdeal i' := by
  have hker : i'.ker = i.ker.comap a := by
    rw [← h.isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso]
    exact ker_pullback_snd_eq_comap_of_flat i a
  exact (Scheme.Modules.pullback a).mapIso (immersionIdealIsoUnitSubmodule i) ≪≫
    Stacks.ClosedSubscheme.pullbackIdealFlatIso a i.ker ≪≫
      eqToIso (congrArg (fun I : X'.IdealSheafData => (I.unitSubmodule.toSheafOfModules : X'.Modules))
        hker.symm) ≪≫ (immersionIdealIsoUnitSubmodule i').symm

/-- The kernel of restriction of an invertible module commutes with flat
base change, expressed through the twisted ideals. -/
def immersionIdealTensorFlatBaseChangeIso
    {Z X Z' X' : Scheme.{u}} {i : Z ⟶ X} [IsClosedImmersion i]
    {a : X' ⟶ X} [Flat a] {i' : Z' ⟶ X'} [IsClosedImmersion i']
    {b : Z' ⟶ Z} (h : IsPullback b i' i a) {F : X.Modules} {F' : X'.Modules}
    (e : (Scheme.Modules.pullback a).obj F ≅ F') :
    (Scheme.Modules.pullback a).obj (idealTensor (immersionIdeal i) F) ≅
      idealTensor (immersionIdeal i') F' := by
  let l := Scheme.Modules.pullback a
  let P : X'.Modules ⥤ X'.Modules :=
    (Stacks.SheafOfModules.Tensor.sheafTensor X'.sheaf).flip.obj (l.obj F)
  let Q : X'.Modules ⥤ X'.Modules :=
    (Stacks.SheafOfModules.Tensor.sheafTensor X'.sheaf).obj (immersionIdeal i')
  let c : l.obj (idealTensor (immersionIdeal i) F) ≅ idealTensor (l.obj (immersionIdeal i)) (l.obj F) :=
    @asIso _ _ _ _ (Stacks.RingedSpace.comparison a.toLRSHom.toShHom (immersionIdeal i) F)
      (Stacks.RingedSpace.comparison_isIso a.toLRSHom.toShHom (immersionIdeal i) F)
  exact c ≪≫ P.mapIso (immersionIdealFlatBaseChangeIso h) ≪≫ Q.mapIso e

end HartshorneC
