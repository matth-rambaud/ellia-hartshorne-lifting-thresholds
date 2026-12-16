module

public import HartshorneC.DivisorWittFrameTransition
public import StacksFrontier.AlgebraicGeometry.ReflexiveHull.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorTrivialization

/-! A rank-one frame produces a local section of the dual sheaf, with the
expected coefficient functional on sections. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {F : X.Modules} {U : X.Opens} (e : Γ(F, U))
  (he : ∀ (V : X.Opens) (hV : V ≤ U),
    Function.Bijective (fun r : Γ(X, V) => r • restrictSection hV e))

/-- The coefficient map for a frame restricted to a subopen. -/
def coefficientInFrame (V : X.Opens) (hV : V ≤ U) : Γ(F, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, V) Γ(F, V)
    (restrictSection hV e)) (he V hV)).symm

theorem coefficientInFrame_symm (V : X.Opens) (hV : V ≤ U) (r : Γ(X, V)) :
    (coefficientInFrame e he V hV).symm r = r • restrictSection hV e := rfl

theorem restrictSection_comp {W V : X.Opens} (h : W ≤ V) (g : V ≤ U) (a : Γ(F, U)) :
    restrictSection h (restrictSection g a) = restrictSection (h.trans g) a := by
  change (F.presheaf.map _ ≫ F.presheaf.map _) a = F.presheaf.map _ a
  rw [← Functor.map_comp]
  rfl

theorem restrictSection_smul_eq {W : X.Opens} (h : W ≤ U) (r : Γ(X, U)) (a : Γ(F, U)) :
    restrictSection h (r • a) = restrictFunction h r • restrictSection h a :=
  F.val.map_smul (homOfLE h).op r a

/-- Dual basis element to an actual trivializing local section. -/
def frameFunctional : Γ(dualSheaf F, U) where
  app V := ModuleCat.ofHom (coefficientInFrame e he V.unop.left (leOfHom V.unop.hom)).toLinearMap
  naturality {V W} m := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    let hV := leOfHom V.unop.hom
    let hW := leOfHom W.unop.hom
    let hm := leOfHom m.unop.left
    change coefficientInFrame e he W.unop.left hW (restrictSection hm x) =
      restrictFunction hm (coefficientInFrame e he V.unop.left hV x)
    apply (coefficientInFrame e he W.unop.left hW).symm.injective
    rw [LinearEquiv.symm_apply_apply, coefficientInFrame_symm]
    have hx : coefficientInFrame e he V.unop.left hV x • restrictSection hV e = x :=
      (coefficientInFrame e he V.unop.left hV).symm_apply_apply x
    rw [← restrictSection_comp hm hV, ← restrictSection_smul_eq, hx]

theorem evalAt_frameFunctional (x : Γ(F, U)) :
    evalAt F (frameFunctional e he) x = coefficientInFrame e he U le_rfl x := rfl

/-- A rank-one trivialization on an affine gives the actual local dual
functional with that value on sections. -/
theorem exists_frameFunctional_of_linearEquiv
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F]
    (hU : IsAffineOpen U) (E : Γ(F, U) ≃ₗ[Γ(X, U)] Γ(X, U)) :
    ∃ t : Γ(dualSheaf F, U), ∀ x : Γ(F, U), evalAt F t x = E x := by
  let e := E.symm 1
  let he := Stacks.Divisors.bijective_smul_symm_one F hU E
  refine ⟨frameFunctional e he, fun x => ?_⟩
  rw [evalAt_frameFunctional]
  apply (coefficientInFrame e he U le_rfl).symm.injective
  rw [LinearEquiv.symm_apply_apply, coefficientInFrame_symm]
  have hres : restrictSection (le_rfl : U ≤ U) e = e := by
    change F.presheaf.map (𝟙 (op U)) e = e
    exact Functor.map_id_apply F.presheaf (op U) e
  rw [hres]
  calc
    x = E.symm (E x) := (E.symm_apply_apply x).symm
    _ = E.symm (E x • (1 : Γ(X, U))) := congrArg E.symm (mul_one (E x)).symm
    _ = _ := E.symm.map_smul (E x) 1

#print axioms exists_frameFunctional_of_linearEquiv

end HartshorneC.WittCurve
