module

public import HartshorneC.DivisorUniformNodeFactor
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct Stacks.ModuleStalk

namespace HartshorneC.BranchSheaf

universe u

/-- Extend a rank-one stalk frame along the local ring map of a scheme
morphism. The new frame sends the base-changed generator to one. -/
def pullbackStalkFrame {X Z : Scheme.{u}} (j : Z ⟶ X) (z : Z) (W : X.Modules)
    (q : (stalkFunctor X (j z)).obj W ≅ ModuleCat.of (X.presheaf.stalk (j z)) (X.presheaf.stalk (j z))) :
    (stalkFunctor Z z).obj ((Scheme.Modules.pullback j).obj W) ≅
      ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z) := by
  let R := X.presheaf.stalk (j z)
  let A := Z.presheaf.stalk z
  let : Algebra R A := (j.stalkMap z).hom.toAlgebra
  let Wj := (Scheme.Modules.pullback j).obj W
  let cX := Stacks.PullbackTensorIso.stalkRestrictEquiv (Z := X.toRingedSpace) (z := j z) W
  let cZ := Stacks.PullbackTensorIso.stalkRestrictEquiv (Z := Z.toRingedSpace) (z := z) Wj
  let q' : (W.presheaf.stalk (j z) : Type u) ≃ₗ[R] R := cX.symm.trans q.toLinearEquiv
  exact ((cZ.trans (Scheme.Modules.pullbackStalkEquiv j W z)).trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) q').trans
      (TensorProduct.AlgebraTensorModule.rid R A A))).toModuleIso

/-- The new frame reads the image of a germ under the pullback unit by
applying the stalk ring map to the original coefficient. -/
theorem pullbackStalkFrame_germ {X Z : Scheme.{u}} (j : Z ⟶ X) (z : Z) (W : X.Modules)
    (q : (stalkFunctor X (j z)).obj W ≅ ModuleCat.of (X.presheaf.stalk (j z)) (X.presheaf.stalk (j z)))
    (U : X.Opens) (hU : j z ∈ U) (s : Γ(W, U)) :
    (pullbackStalkFrame j z W q).hom
      (((Scheme.Modules.pullback j).obj W).presheaf.germ (j ⁻¹ᵁ U) z hU
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app W).val.app (op U) s)) =
      (j.stalkMap z).hom (q.hom (W.presheaf.germ U (j z) hU s)) := by
  let R := X.presheaf.stalk (j z)
  let A := Z.presheaf.stalk z
  let : Algebra R A := (j.stalkMap z).hom.toAlgebra
  let Wj := (Scheme.Modules.pullback j).obj W
  let cX := Stacks.PullbackTensorIso.stalkRestrictEquiv (Z := X.toRingedSpace) (z := j z) W
  let q' : (W.presheaf.stalk (j z) : Type u) ≃ₗ[R] R := cX.symm.trans q.toLinearEquiv
  let t := W.presheaf.germ U (j z) hU s
  let f := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) q').trans
      (TensorProduct.AlgebraTensorModule.rid R A A)
  let v : Wj.presheaf.stalk z := Wj.presheaf.germ (j ⁻¹ᵁ U) z hU
    (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app W).val.app (op U) s)
  have he : f ((Scheme.Modules.pullbackStalkEquiv j W z) v) = f ((1 : A) ⊗ₜ[R] t) :=
    congrArg f (Scheme.Modules.pullbackStalkEquiv_germ j W z U hU s)
  have hc : cX.symm t = t := cX.symm_apply_eq.mpr rfl
  have hq : q' t = q.hom t := congrArg (fun w => q.hom w) hc
  change f ((Scheme.Modules.pullbackStalkEquiv j W z) v) = (algebraMap R A) (q.hom t)
  exact he.trans (by simp [f, hq, Algebra.smul_def])

/-- Coefficients in a pair of frames on the stalk commute with pullback
when both frames are transported by the stalk base-change isomorphism. -/
theorem coefficientInFrame_pullback {X Z : Scheme.{u}} (j : Z ⟶ X) (z : Z)
    {N W : X.Modules} (t : N ⟶ W)
    (e : (stalkFunctor X (j z)).obj N ≅ ModuleCat.of (X.presheaf.stalk (j z)) (X.presheaf.stalk (j z)))
    (q : (stalkFunctor X (j z)).obj W ≅ ModuleCat.of (X.presheaf.stalk (j z)) (X.presheaf.stalk (j z))) :
    coefficientInFrame (pullbackStalkFrame j z N e)
      ((stalkFunctor Z z).map ((Scheme.Modules.pullback j).map t)) (pullbackStalkFrame j z W q).hom =
      (j.stalkMap z).hom (coefficientInFrame e ((stalkFunctor X (j z)).map t) q.hom) := by
  let x := j z
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  let t' := (Scheme.Modules.pullback j).map t
  let Nj := (Scheme.Modules.pullback j).obj N
  let e' := pullbackStalkFrame j z N e
  let q' := pullbackStalkFrame j z W q
  let v : (stalkFunctor X x).obj N := e.inv (1 : X.presheaf.stalk x)
  obtain ⟨U, hU, s, hv⟩ := N.presheaf.exists_germ_eq v
  let sj := (adj.unit.app N).val.app (op U) s
  have hvg : e'.hom (Nj.presheaf.germ (j ⁻¹ᵁ U) z hU sj) = (1 : Z.presheaf.stalk z) := by
    refine (pullbackStalkFrame_germ j z N e U hU s).trans ?_
    have h := ConcreteCategory.congr_hom e.inv_hom_id (1 : X.presheaf.stalk x)
    exact (congrArg (fun w => (j.stalkMap z).hom (e.hom w)) hv).trans
      ((congrArg ((j.stalkMap z).hom) h).trans (map_one _))
  have hgr : Nj.presheaf.germ (j ⁻¹ᵁ U) z hU sj = e'.inv (1 : Z.presheaf.stalk z) :=
    e'.toLinearEquiv.injective (hvg.trans
      (ConcreteCategory.congr_hom e'.inv_hom_id (1 : Z.presheaf.stalk z)).symm)
  have hnat : t ≫ adj.unit.app W = adj.unit.app N ≫ (Scheme.Modules.pushforward j).map t' :=
    adj.unit.naturality t
  have hs : (adj.unit.app W).val.app (op U) (t.val.app (op U) s) =
      t'.val.app (op (j ⁻¹ᵁ U)) sj := congrArg (fun (t₀ : N ⟶
        (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj W)) => t₀.val.app (op U) s) hnat
  have hg := AlgebraicGeometry.SheafOfModules.stalkMap_germ Z.ringCatSheaf z t'
    (j ⁻¹ᵁ U) hU sj
  have hg₀ := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf x t U hU s
  change q'.hom ((stalkFunctor Z z).map t' (e'.inv (1 : Z.presheaf.stalk z))) =
    (j.stalkMap z).hom (q.hom ((stalkFunctor X x).map t v))
  refine (congrArg (fun r => q'.hom ((stalkFunctor Z z).map t' r)) hgr.symm).trans ?_
  refine (congrArg (fun r => q'.hom r) hg).trans ?_
  refine (congrArg (fun r => q'.hom (((Scheme.Modules.pullback j).obj W).presheaf.germ
    (j ⁻¹ᵁ U) z hU r)) hs.symm).trans ?_
  exact (pullbackStalkFrame_germ j z W q U hU (t.val.app (op U) s)).trans
    ((congrArg (fun r => (j.stalkMap z).hom (q.hom r)) hg₀.symm).trans
      (congrArg (fun r => (j.stalkMap z).hom (q.hom ((stalkFunctor X x).map t r))) hv))

end HartshorneC.BranchSheaf
