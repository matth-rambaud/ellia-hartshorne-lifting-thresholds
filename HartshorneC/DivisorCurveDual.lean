module

public import HartshorneC.DivisorCurveTwists
public import HartshorneC.DivisorVanishingSurfaceDuality
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf negativeTwist)
open Stacks.Duality

namespace HartshorneC

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The dualizing module of a proper scheme over a field in the derived model
used by Serre duality. -/
abbrev curveDualizingModule {k : Type u} [Field k] {S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) [IsProper p] : S.Modules :=
  relativeDualizingModule p (isQuasicoherent_homology_derivedPushforward_of_qcqs p)
    (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))

section Surface

variable {k : Type u} [Field k] {r : ℕ} {S : Scheme.{u}} [HasExt.{u} S.Modules]
variable (p : S ⟶ Spec (.of k)) [IsProper p]
variable (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k r))

/-- In degree one, tensoring the negative Cartier twist by a fixed projective
twist is dual to tensoring the dualizing module by the complementary twist. -/
theorem subsingleton_ext_unit_curveIdeal_of_dual
    (hCM : IsCohenMacaulay S) (hequi : TopologicalSpace.Equidimensional S)
    (hdim : topologicalKrullDim S = 2) (M : S.Modules) (e n : ℤ)
    (D : S.IdealSheafData) [IsEffectiveCartierDivisor D]
    (hDpos : invertibleSheaf D ≅ idealTensor M (curveTwist i n))
    (hv : Subsingleton (Ext.{u} S.unitModule
      (idealTensor (idealTensor (curveDualizingModule p) M) (curveTwist i (n - e))) 1)) :
    Subsingleton (Ext.{u} S.unitModule (idealTensor (negativeTwist D) (curveTwist i e)) 1) := by
  let W := curveDualizingModule p
  let N : S.Modules := negativeTwist D
  let L : S.Modules := invertibleSheaf D
  let H := curveTwist i e
  let Hinv := curveTwist i (-e)
  let G := idealTensor (idealTensor W M) (curveTwist i (n - e))
  let F : S.Modules := N ⊗ H
  let : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property N :=
    Stacks.Divisors.stacksIsInvertible_negativeTwist D
  let : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property L :=
    Stacks.Divisors.isInvertible_invertibleSheaf D
  let : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property Hinv :=
    curveTwist_isInvertible i (-e)
  let : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr (curveTwist_isInvertible i e)
  have hF : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property F :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf S.presheaf S.ringCatSheaf.property N H
  let : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property F :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry S.presheaf S.ringCatSheaf.property F).mp hF
  let : F.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible F
  let swap : H ⊗ L ≅ L ⊗ H :=
    Stacks.SheafOfModules.tensorSheafBraiding S.sheaf.obj S.ringCatSheaf.property H L
  let pair : N ⊗ L ≅ S.unitModule := Stacks.Divisors.invertibleSheafPairing' D
  let e₁ : F ⊗ L ≅ H :=
    α_ N H L ≪≫ whiskerLeftIso N swap ≪≫ (α_ N L H).symm ≪≫
      whiskerRightIso pair H ≪≫ λ_ H
  let e₂ : H ⊗ Hinv ≅ S.unitModule :=
    curveTwistTensorIso i e (-e) ≪≫ eqToIso (congrArg (curveTwist i) (add_neg_cancel e)) ≪≫
      curveTwistZeroIso i
  let e₃ : (W ⊗ L) ⊗ Hinv ≅ G :=
    whiskerRightIso (whiskerLeftIso W hDpos ≪≫ (α_ W M (curveTwist i n)).symm) Hinv ≪≫
      α_ (W ⊗ M) (curveTwist i n) Hinv ≪≫
      whiskerLeftIso (W ⊗ M) (curveTwistTensorIso i n (-e) ≪≫
        eqToIso (congrArg (curveTwist i) (sub_eq_add_neg n e).symm))
  let t₁ : zExt F W 1 ≃+ zExt H (W ⊗ L) 1 :=
    (AlgebraicGeometry.zExtTensorInvertibleAddEquiv L F W 1).trans
      (zExt.congrAddEquiv e₁ (Iso.refl _) 1)
  let t₂ : zExt H (W ⊗ L) 1 ≃+ zExt S.unitModule G 1 :=
    (AlgebraicGeometry.zExtTensorInvertibleAddEquiv Hinv H (W ⊗ L) 1).trans
      (zExt.congrAddEquiv e₂ e₃ 1)
  let t₃ : zExt S.unitModule G 1 ≃+ Ext.{u} S.unitModule G 1 := Ext.homAddEquiv.symm
  let t := (t₁.trans t₂).trans t₃
  have hz : Subsingleton (zExt F W 1) := ⟨fun x y => t.injective (hv.elim (t x) (t y))⟩
  let := Scheme.linearOver p
  let dual := dualizingModuleExtEquivOfIsProper p hCM hequi 2 hdim F 1
  exact subsingleton_ext_unit_of_serreDual p F 1 dual.toEquiv hz

include p in
/-- For a fixed invertible residual class and a fixed projective twist, sufficiently
large positive Cartier twists have vanishing first cohomology in that negative
Cartier twist. -/
theorem exists_subsingleton_ext_unit_curveIdeal_twist
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules] [IsClosedImmersion i]
    (hCM : IsCohenMacaulay S) (hequi : TopologicalSpace.Equidimensional S)
    (hdim : topologicalKrullDim S = 2) (M : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property M] (e : ℤ) :
    ∃ b : ℤ, ∀ n : ℤ, b ≤ n → ∀ (D : S.IdealSheafData) [IsEffectiveCartierDivisor D],
      (invertibleSheaf D ≅ idealTensor M (curveTwist i n)) →
      Subsingleton (Ext.{u} S.unitModule (idealTensor (negativeTwist D) (curveTwist i e)) 1) := by
  let W := curveDualizingModule p
  let : W.IsCoherent := (relativeDualizingModule_isCoherent_cohenMacaulay_supp_of_isProper p hCM hequi).1
  have hWM : (idealTensor W M).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible S W M
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_curveTwist i _ hWM 1 (by decide)
  refine ⟨b + e, ?_⟩
  intro n hn D hD hpos
  exact subsingleton_ext_unit_curveIdeal_of_dual p i hCM hequi hdim M e n D hpos
    (hb (n - e) (by omega))

end Surface

end HartshorneC
