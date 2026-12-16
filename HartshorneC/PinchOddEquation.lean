module

public import HartshorneC.DivisorConnectionFrames
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafKer
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

/-! A connection on the ideal of a divisor lifts its relative conormal differential. -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory Opposite TopologicalSpace
open Stacks.ClosedImmersion
open scoped TensorProduct

namespace HartshorneC.PinchOdd

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

variable {Z X S : Scheme.{u}} (i : Z ⟶ X) (p : X ⟶ S)

local notation "I" => idealSheaf i.toLRSHom.toShHom
local notation "ιI" => idealSheafι i.toLRSHom.toShHom
local notation "Ω" => relativeDifferentials p
local notation "T" => moduleConnectionTarget p I
local notation "δ" => universalRelativeDerivation p
local notation "η" => (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app Ω

private abbrev coeff {U : X.Opensᵒᵖ} (y : (I).val.obj U) : X.ringCatSheaf.obj.obj U :=
  (ιI).val.app U y

private def idealTensorActionPre :
    PresheafOfModules.tensorObj (I).val (Ω).val ⟶ (Ω).val :=
  PresheafOfModules.tensorMk
    (fun _ y a => coeff i y • a)
    (fun U y z a => by
      have h := ((ιI).val.app U).hom.map_add y z
      change coeff i (y + z) = coeff i y + coeff i z at h
      rw [h, add_smul])
    (fun U b y a => by
      change X.ringCatSheaf.obj.obj U at b
      have h := ((ιI).val.app U).hom.map_smul b y
      change coeff i (b • y) = b * coeff i y at h
      rw [h, mul_smul])
    (fun _ y a b => smul_add (coeff i y) a b)
    (fun U b y a => by
      change X.ringCatSheaf.obj.obj U at b
      change coeff i y • (b • a) = b • (coeff i y • a)
      rw [← mul_smul, ← mul_smul]
      exact congrArg (fun r : X.ringCatSheaf.obj.obj U => r • a)
        (mul_comm (show Γ(X, U.unop) from coeff i y) (show Γ(X, U.unop) from b)))
    (fun {U V} k y a => by
      change (Ω).val.map k (coeff i y • a) =
        coeff i (U := V) ((I).val.map k y) • (Ω).val.map k a
      refine (PresheafOfModules.map_smul (Ω).val k (coeff i y) a).trans ?_
      exact congrArg (fun c : X.ringCatSheaf.obj.obj V => c • (Ω).val.map k a)
        (PresheafOfModules.naturality_apply (ιI).val k y).symm)

/-- The map `I ⊗ Ω_{X/S} → Ω_{X/S}` induced by the ideal inclusion. -/
def idealTensorAction : T ⟶ Ω :=
  PresheafOfModules.tensorSheafDesc (Osharp := X.sheaf) (idealTensorActionPre i p)

theorem idealTensorAction_tmul (U : X.Opensᵒᵖ) (y : (I).val.obj U) (a : (Ω).val.obj U) :
    (idealTensorAction i p).val.app U (connectionTmul p I U y a) = (show X.ringCatSheaf.obj.obj U from (ιI).val.app U y) • a := by
  refine (PresheafOfModules.tensorSheafDesc_unit (Osharp := X.sheaf)
    (idealTensorActionPre i p) U y a).trans ?_
  exact PresheafOfModules.tensorMk_tmul _ _ _ _ _ _ _ _ _

/-- The relative derivative of an ideal section, corrected by the connection, is linear
over the structure sheaf. -/
def idealEquationDifferential (nabla : ModuleConnection p I) : I ⟶ Ω :=
  ⟨{
    app U := ModuleCat.ofHom
      { toFun := fun y => (δ).d (X := U) (coeff i y) -
          (idealTensorAction i p).val.app U (nabla.d U y)
        map_add' := fun y z => by
          change (δ).d (((ιI).val.app U).hom (y + z)) -
            (idealTensorAction i p).val.app U (nabla.d U (y + z)) = _
          simp only [map_add, coeff]
          abel
        map_smul' := fun r y => by
          change (δ).d (((ιI).val.app U).hom (r • y)) -
            (idealTensorAction i p).val.app U (nabla.d U (r • y)) =
            r • ((δ).d (coeff i y) - (idealTensorAction i p).val.app U (nabla.d U y))
          rw [((ιI).val.app U).hom.map_smul, smul_eq_mul, (δ).d_mul, nabla.leibniz,
            ((idealTensorAction i p).val.app U).hom.map_add,
            ((idealTensorAction i p).val.app U).hom.map_smul, idealTensorAction_tmul, smul_sub]
          abel }
    naturality := fun {U V} k => by
      ext y
      change (δ).d (coeff i (U := V) ((I).val.map k y)) -
        (idealTensorAction i p).val.app V (nabla.d V ((I).val.map k y)) =
        (Ω).val.map k ((δ).d (coeff i y) - (idealTensorAction i p).val.app U (nabla.d U y))
      rw [((Ω).val.map k).hom.map_sub, ← PresheafOfModules.naturality_apply
        (idealTensorAction i p).val, nabla.d_restrict]
      have h := PresheafOfModules.naturality_apply (ιI).val k y
      change coeff i (U := V) ((I).val.map k y) = X.presheaf.map k (coeff i y) at h
      have hd : (δ).d (X := V) (X.presheaf.map k (coeff i y)) =
          (Ω).val.map k ((δ).d (X := U) (coeff i y)) := (δ).d_map k (coeff i y)
      rw [h, hd]
      rfl
  }⟩

/-- The local value of the corrected derivative of a section of the ideal. -/
theorem idealEquationDifferential_app (nabla : ModuleConnection p I)
    (V : X.Opens) (y : (I).val.obj (op V)) :
    (idealEquationDifferential i p nabla).val.app (op V) y =
      (δ).d ((ιI).val.app (op V) y) -
        (idealTensorAction i p).val.app (op V) (nabla.d (op V) y) := by
  unfold idealEquationDifferential
  exact Eq.trans (Eq.refl _) (Eq.refl _)

private theorem coeff_zero_app (V : X.Opens) (y : (I).val.obj (op V)) :
    i.app V (coeff i y) = 0 := by
  have hh : coeff i y ∈ LinearMap.range ((ιI).val.app (op V)).hom := ⟨y, rfl⟩
  rw [range_idealSheafι_val_app] at hh
  exact hh

private theorem idealTensorAction_comp_unit : idealTensorAction i p ≫ η = 0 := by
  apply PresheafOfModules.tensorSheaf_hom_ext (Osharp := X.sheaf) (F := I) (G := Ω)
  intro U y a
  change (η).val.app U ((idealTensorAction i p).val.app U (connectionTmul p I U y a)) = 0
  rw [idealTensorAction_tmul]
  change ((η).val.app U).hom (coeff i y • a) = 0
  rw [map_smul]
  let a' : ((Scheme.Modules.pullback i).obj Ω).val.obj (op (i ⁻¹ᵁ U.unop)) := (η).val.app U a
  change i.app U.unop (coeff i y) • a' = 0
  rw [coeff_zero_app, zero_smul]

/-- Restricting the corrected derivative to the divisor recovers the relative derivative
of the local equation. -/
theorem idealEquationDifferential_restrict (nabla : ModuleConnection p I)
    (V : X.Opens) (y : (I).val.obj (op V)) :
    (η).val.app (op V) ((idealEquationDifferential i p nabla).val.app (op V) y) =
      (η).val.app (op V) ((δ).d ((ιI).val.app (op V) y)) := by
  change ((η).val.app (op V)).hom ((δ).d (coeff i y) -
    (idealTensorAction i p).val.app (op V) (nabla.d (op V) y)) = _
  rw [map_sub]
  have h := congrArg (fun t : T ⟶ (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj Ω) => t.val.app (op V) (nabla.d (op V) y))
    (idealTensorAction_comp_unit i p)
  change (η).val.app (op V) ((idealTensorAction i p).val.app (op V) (nabla.d (op V) y)) = 0 at h
  rw [h, sub_zero]

#print axioms idealEquationDifferential_restrict

end HartshorneC.PinchOdd
