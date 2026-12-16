module

public import HartshorneC.DivisorConnectionRationalFrames
public import Mathlib.AlgebraicGeometry.FunctionField
public import StacksFrontier.AlgebraicGeometry.AffineDifferentials.SpecKaehlerEquiv
public import StacksFrontier.AlgebraicGeometry.DeRham.FirstChernClass.HodgeFirstChernClass
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Stalk

/-!
# Reading the relative differential at the generic point

Pullback along the morphism from the spectrum of the generic stalk, followed
by the comparison between relative and Kähler differentials, gives the
rational reading of a local regular differential. The map intertwines
restriction, scalar multiplication, and the universal derivation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom Stacks.AlgebraicGeometry.AffineDifferentials
open scoped KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k))

local notation "K" => Y.functionField
local notation "η" => Y.fromSpecStalk (genericPoint Y)

/-- The structure map of the function field over the ground field. -/
abbrev genericSpecRingHom : CommRingCat.of k ⟶ K := Spec.preimage (η ≫ f)

/-- The function field algebra induced by the structure map of the scheme. -/
@[instance_reducible]
def genericSpecAlgebra : Algebra k K := (genericSpecRingHom f).hom.toAlgebra

local notation "pη" => Spec.map (genericSpecRingHom f)
local notation "Ω" => relativeDifferentials f
local notation "Ωη" => relativeDifferentials pη

/-- The commutative square for pullback to the generic point over the same base. -/
theorem genericSpec_comm : η ≫ f = pη ≫ 𝟙 _ := by
  rw [Category.comp_id, Spec.map_preimage]

/-- The linear comparison between rational Kähler differentials and the
sheaf of relative differentials on the spectrum of the function field. -/
def genericKaehlerEquiv :
    letI := genericSpecAlgebra f
    Ω[K⁄k] ≃ₗ[K] ↥(moduleSpecΓFunctor.obj Ωη) :=
  letI := genericSpecAlgebra f
  (exists_specKaehlerEquiv (genericSpecRingHom f) rfl).choose

@[simp] theorem genericKaehlerEquiv_D (a : K) :
    letI := genericSpecAlgebra f
    genericKaehlerEquiv f (KaehlerDifferential.D k K a) =
      (universalRelativeDerivation pη).d ((Scheme.ΓSpecIso K).inv.hom a) := by
  let := genericSpecAlgebra f
  exact (exists_specKaehlerEquiv (genericSpecRingHom f) rfl).choose_spec a

private theorem genericPoint_mem (U : Y.Opens) (hU : Nonempty U) : genericPoint Y ∈ U :=
  ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

/-- The entire spectrum of the function field lies over each nonempty open. -/
theorem genericSpec_le_preimage (U : Y.Opens) (hU : Nonempty U) :
    (⊤ : (Spec K).Opens) ≤ η ⁻¹ᵁ U :=
  le_preimage_fromSpecStalk_of_mem (genericPoint Y) U (genericPoint_mem U hU)

/-- Pullback of a differential to the spectrum of the function field and
restriction to its whole space. -/
def genericPullbackForm (U : Y.Opens) (hU : Nonempty U) :
    (Ω).val.obj (op U) →+ (Ωη).val.obj (op ⊤) where
  toFun a := restrictSection Ωη (genericSpec_le_preimage U hU)
    (((relativeDifferentialsPushforwardMap η f pη (𝟙 _) (genericSpec_comm f)).val.app (op U)).hom a)
  map_zero' := by
    rw [map_zero]
    exact ((Ωη).presheaf.map (homOfLE (genericSpec_le_preimage U hU)).op).hom.map_zero
  map_add' a b := by rw [map_add, restrictSection_add]

/-- A local regular differential read as a Kähler differential of the
function field. -/
def genericForm (U : Y.Opens) (hU : Nonempty U) :
    letI := genericSpecAlgebra f
    (Ω).val.obj (op U) →+ Ω[K⁄k] :=
  (genericKaehlerEquiv f).symm.toAddEquiv.toAddMonoidHom.comp (genericPullbackForm f U hU)

/-- Pullback of a universal differential is the universal differential of
the pulled-back function. -/
theorem genericPullbackForm_d (U : Y.Opens) (hU : Nonempty U) (a : Γ(Y, U)) :
    genericPullbackForm f U hU ((universalRelativeDerivation f).d a) =
      (universalRelativeDerivation pη).d (((η).appLE U ⊤ (genericSpec_le_preimage U hU)).hom a) := by
  change restrictSection Ωη (genericSpec_le_preimage U hU)
    (((relativeDifferentialsPushforwardMap η f pη (𝟙 _) (genericSpec_comm f)).val.app (op U)).hom
      ((universalRelativeDerivation f).d a)) = _
  rw [relativeDifferentialsPushforwardMap_d]
  have hd := ((universalRelativeDerivation pη).d_map
    (homOfLE (genericSpec_le_preimage U hU)).op (((η).app U).hom a)).symm
  exact hd

@[simp] theorem genericForm_d (U : Y.Opens) (hU : Nonempty U) (a : Γ(Y, U)) :
    letI := genericSpecAlgebra f
    genericForm f U hU ((universalRelativeDerivation f).d a) =
      KaehlerDifferential.D k K (letI := hU; Y.germToFunctionField U a) := by
  let := genericSpecAlgebra f
  let := hU
  change (genericKaehlerEquiv f).symm (genericPullbackForm f U hU ((universalRelativeDerivation f).d a)) = _
  rw [genericPullbackForm_d, fromSpecStalk_appLE_top_apply, ← genericKaehlerEquiv_D,
    LinearEquiv.symm_apply_apply]

/-- Restricting a local differential first gives the same rational differential. -/
theorem genericForm_restrict {U V : Y.Opens} (h : V ≤ U) (hU : Nonempty U) (hV : Nonempty V)
    (a : (Ω).val.obj (op U)) : genericForm f V hV (restrictSection Ω h a) = genericForm f U hU a := by
  change (genericKaehlerEquiv f).symm (genericPullbackForm f V hV (restrictSection Ω h a)) =
    (genericKaehlerEquiv f).symm (genericPullbackForm f U hU a)
  apply congrArg (genericKaehlerEquiv f).symm
  let phi := relativeDifferentialsPushforwardMap η f pη (𝟙 _) (genericSpec_comm f)
  have hnat := PresheafOfModules.naturality_apply phi.val (homOfLE h).op a
  let hpre : η ⁻¹ᵁ V ≤ η ⁻¹ᵁ U := (Opens.map (η).base).monotone h
  change ((phi.val.app (op V)).hom (restrictSection Ω h a)) =
    restrictSection Ωη hpre ((phi.val.app (op U)).hom a) at hnat
  change restrictSection Ωη (genericSpec_le_preimage V hV)
      ((phi.val.app (op V)).hom (restrictSection Ω h a)) =
    restrictSection Ωη (genericSpec_le_preimage U hU) ((phi.val.app (op U)).hom a)
  rw [hnat, restrictSection_trans]

/-- The pullback of a differential is semilinear over the pullback of functions. -/
theorem genericPullbackForm_smul (U : Y.Opens) (hU : Nonempty U) (a : Γ(Y, U)) (s : (Ω).val.obj (op U)) :
    genericPullbackForm f U hU (a • s) =
      ((η).appLE U ⊤ (genericSpec_le_preimage U hU)).hom a • genericPullbackForm f U hU s := by
  let phi := relativeDifferentialsPushforwardMap η f pη (𝟙 _) (genericSpec_comm f)
  let pull (x : (Ω).val.obj (op U)) : (Ωη).val.obj (op ((η) ⁻¹ᵁ U)) := (phi.val.app (op U)).hom x
  have hsmul : pull (a • s) = ((η).app U).hom a • pull s := (phi.val.app (op U)).hom.map_smul a s
  change restrictSection Ωη (genericSpec_le_preimage U hU) (pull (a • s)) = _
  rw [hsmul, restrictSection_smul]
  rfl

/-- Multiplication of a regular form by a function reads as multiplication
by the image of that function in the function field. -/
theorem genericForm_smul (U : Y.Opens) (hU : Nonempty U) (a : Γ(Y, U)) (s : (Ω).val.obj (op U)) :
    genericForm f U hU (a • s) = (letI := hU; Y.germToFunctionField U a) • genericForm f U hU s := by
  change (genericKaehlerEquiv f).symm (genericPullbackForm f U hU (a • s)) = _
  rw [genericPullbackForm_smul, fromSpecStalk_appLE_top_apply]
  exact (genericKaehlerEquiv f).symm.map_smul _ _

/-- The rational reading with its functorial properties. Injectivity can be
supplied using the torsion-free differentials of a smooth integral scheme. -/
def genericDifferentialReading
    (hinj : ∀ (U : Y.Opens) (hU : Nonempty U), Function.Injective (genericForm f U hU)) :
    letI := genericSpecAlgebra f
    RationalDifferentialReading f (KaehlerDifferential.D k K) :=
  letI := genericSpecAlgebra f
  { functions := fun U hU => letI := hU; (Y.germToFunctionField U).hom
    forms := genericForm f
    injective := hinj
    restrict_forms := genericForm_restrict f
    smul := genericForm_smul f
    derivative := genericForm_d f }

#print axioms genericForm_d
#print axioms genericForm_restrict
#print axioms genericForm_smul
#print axioms genericDifferentialReading

end HartshorneC.DivisorConnection
