module

public import HartshorneC.IncidenceCartierFrames
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HartshorneC.Configuration Stacks.Divisors
open scoped TensorProduct

namespace HartshorneC.BranchSheaf

universe u

variable {X : Scheme.{u}}

theorem cartierFrame_quasicoherent (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M] :
    M.IsQuasicoherent := by
  let : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M :=
    Stacks.InvertibleBridge.stacksIsInvertible_of_algebraicGeometryIsInvertible
  exact Stacks.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible X M

theorem twistedBranchModule_quasicoherent (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M]
    (I : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I) :
    (twistedBranchModule M I).IsQuasicoherent := by
  have : M.IsQuasicoherent := cartierFrame_quasicoherent M
  have : IsEffectiveCartierDivisor I := hI
  have : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (idealBranchModule I) := stacksIsInvertible_negativeTwist I
  have : (idealBranchModule I).IsQuasicoherent :=
    Stacks.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible X _
  exact @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace M (idealBranchModule I)
    ‹M.IsQuasicoherent› ‹(idealBranchModule I).IsQuasicoherent›

/-- On any open, the inclusion sends the tensor of a section of the
ambient twist and a section of the branch ideal to their product. -/
theorem twistedBranchInclusion_app_tensor (M : X.Modules) (I : X.IdealSheafData)
    (U : X.Opens) (s : M.val.obj (op U)) (t : (idealBranchModule I).val.obj (op U)) :
    (twistedBranchInclusion M I).val.app (op U)
        ((PresheafOfModules.tensorSheafUnit M (idealBranchModule I)).app (op U) (s ⊗ₜ t)) =
      idealInclusionValue I U t • s := by
  let j := idealBranchInclusion I
  let e := (branchTensorUnitIso M).hom
  have h := SheafOfModules.TensorStalkMaps.tensorHom_unit
    (Osharp := X.sheaf) (𝟙 M) j (op U) s t
  have hs : (𝟙 M : M ⟶ M).val.app (op U) s = s := rfl
  rw [hs] at h
  exact (congrArg (e.val.app (op U)) h).trans <|
    Stacks.SheafOfModules.tensorLeftFunctorObjUnitIso_hom_app
      X.sheaf.obj X.ringCatSheaf.property M (op U) s (idealInclusionValue I U t)

end HartshorneC.BranchSheaf

namespace HartshorneC.LabelledSurface

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)

abbrev unionIdeal : (projectiveHypersurface q).IdealSheafData :=
  F.leftIdeal * F.rightIdeal

theorem unionIdeal_cartier : IsEffectiveCartierDivisor F.unionIdeal :=
  isEffectiveCartierDivisor_mul _ _ F.leftIdeal_cartier F.rightIdeal_cartier

/-- The ideal of the doubled union of the two families. -/
abbrev doubleUnionIdeal : (projectiveHypersurface q).IdealSheafData :=
  F.unionIdeal ^ 2

theorem doubleUnionIdeal_cartier : IsEffectiveCartierDivisor F.doubleUnionIdeal := by
  rw [doubleUnionIdeal, pow_two]
  exact isEffectiveCartierDivisor_mul _ _ F.unionIdeal_cartier F.unionIdeal_cartier

abbrev unionTwist : (projectiveHypersurface q).Modules :=
  invertibleSheaf F.unionIdeal

instance unionTwist_invertible :
    SheafOfModules.IsInvertible (projectiveHypersurface q).presheaf
      (projectiveHypersurface q).ringCatSheaf.property F.unionTwist :=
  haveI := F.unionIdeal_cartier
  isInvertible_invertibleSheaf F.unionIdeal

/-- The ambient twist for the branch sheaves, the dual of the squared union ideal. -/
abbrev doubleUnionTwist : (projectiveHypersurface q).Modules :=
  invertibleSheaf F.doubleUnionIdeal

instance doubleUnionTwist_invertible :
    SheafOfModules.IsInvertible (projectiveHypersurface q).presheaf
      (projectiveHypersurface q).ringCatSheaf.property F.doubleUnionTwist :=
  haveI := F.doubleUnionIdeal_cartier
  isInvertible_invertibleSheaf F.doubleUnionIdeal

end HartshorneC.LabelledSurface
