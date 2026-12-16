module

public import HartshorneC.DivisorConnectionGenericPoint

/-!
# Reading chart coefficients in the function field

The function-field germ on a nonempty chart is a homomorphism of algebras
over the ground field. This relates the algebraic chart calculations to
the rational reading of actual scheme differentials.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open scoped KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k))

local notation "K" => Y.functionField
local notation "η" => Y.fromSpecStalk (genericPoint Y)

/-- The ground-field algebra on the ring of sections of a chart. -/
@[instance_reducible]
def chartAlgebra (U : Y.Opens) : Algebra k Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra

/-- The structure map of the function field factors through any nonempty chart. -/
theorem genericSpecRingHom_eq_chart (U : Y.Opens) (hne : Nonempty U) :
    letI := hne
    genericSpecRingHom f = (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top ≫ Y.germToFunctionField U := by
  let := hne
  have hy : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hne)
  have heq : (Spec.map (genericSpecRingHom f)).appTop ≫ (Scheme.ΓSpecIso K).hom =
      (Scheme.ΓSpecIso (.of k)).hom ≫ genericSpecRingHom f :=
    Scheme.ΓSpecIso_naturality (genericSpecRingHom f)
  rw [Spec.map_preimage] at heq
  calc
    genericSpecRingHom f = (Scheme.ΓSpecIso (.of k)).inv ≫ (η ≫ f).appTop ≫ (Scheme.ΓSpecIso K).hom := by
      rw [heq, Iso.inv_hom_id_assoc]
    _ = _ := by
      rw [show (η ≫ f).appTop = (η ≫ f).appLE ⊤ ⊤ le_top from Scheme.Hom.app_eq_appLE _,
        ← Scheme.Hom.appLE_comp_appLE η f ⊤ U ⊤ le_top
        (genericSpec_le_preimage U hne), fromSpecStalk_appLE_top (genericPoint Y) hy]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The germ map on a nonempty chart respects the chosen ground-field algebras. -/
def chartGenericAlgHom (U : Y.Opens) (hne : Nonempty U) :
    letI := chartAlgebra f U
    letI := genericSpecAlgebra f
    Γ(Y, U) →ₐ[k] K :=
  letI := hne
  letI := chartAlgebra f U
  letI := genericSpecAlgebra f
  { toRingHom := (Y.germToFunctionField U).hom
    commutes' := fun a => by
      have h := congrArg (fun g : CommRingCat.of k ⟶ K => g a) (genericSpecRingHom_eq_chart f U hne)
      exact h.symm }

/-- Restriction of a chart function has the same value in the function field. -/
theorem chartGenericAlgHom_restrict {U V : Y.Opens} (h : V ≤ U) (hne : Nonempty U)
    (hneV : Nonempty V) (a : Γ(Y, U)) :
    chartGenericAlgHom f V hneV (restrictFunction h a) = chartGenericAlgHom f U hne a := by
  have hy : genericPoint Y ∈ V :=
    ((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr (by simpa using hneV)
  exact Y.presheaf.germ_res_apply (homOfLE h) (genericPoint Y) hy a

/-- The ground-field structure maps on chart rings commute with restriction. -/
theorem restrict_chartAlgebraMap {U V : Y.Opens} (h : V ≤ U) (a : k) :
    restrictFunction h (letI := chartAlgebra f U; algebraMap k Γ(Y, U) a) =
      (letI := chartAlgebra f V; algebraMap k Γ(Y, V) a) := by
  have he := ConcreteCategory.congr_hom
    (f.appLE_map (U := ⊤) (V := U) (V' := V) le_top (homOfLE h).op)
    ((Scheme.ΓSpecIso (.of k)).inv a)
  exact he

/-- A rational multiple of a regular differential is represented by a
regular form when its coefficient is the image of a chart function. -/
theorem exists_form_of_regular_coefficient (U : Y.Opens) (hne : Nonempty U)
    (omega : (relativeDifferentials f).val.obj (op U)) (r : Γ(Y, U)) :
    ∃ beta : (relativeDifferentials f).val.obj (op U),
      genericForm f U hne beta = chartGenericAlgHom f U hne r • genericForm f U hne omega :=
  ⟨r • omega, genericForm_smul f U hne r omega⟩

#print axioms chartGenericAlgHom
#print axioms chartGenericAlgHom_restrict
#print axioms restrict_chartAlgebraMap
#print axioms exists_form_of_regular_coefficient

end HartshorneC.DivisorConnection
