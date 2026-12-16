module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

/-! Glue the ideals of corrected local embedded lifts. This realizes the
flat closed subscheme without choosing new abstract source gluings. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.IdealSheaf

namespace HartshorneC.WittCurve

universe u v

variable {S T T₀ C : Scheme.{u}} [IsAffine S] [QuasiSeparatedSpace T]
  (p : T ⟶ S) (ρ : T₀ ⟶ T) [IsAffineHom ρ]
  (j : C ⟶ T₀) [IsClosedImmersion j]
  {J : Type v} [Finite J] (U : J → T.affineOpens)
  (hU : ⨆ a, (U a).val = ⊤)
  (I : ∀ a, Ideal Γ(T, (U a).val))

include hU in
/-- The locally flat corrected images of lifted charts glue to a globally
flat closed immersion whose specified special fibre is the original
immersion. -/
theorem exists_flat_closed_image_glued
    (hc : IsCompatibleOnAffineOpens (fun a => (U a).val) I)
    (hflat : ∀ a, ((Ideal.Quotient.mk (I a)).comp (p.appLE ⊤ (U a).val le_top).hom).Flat)
    (hred : ∀ a, (I a).map (ρ.app (U a).val).hom =
      j.ker.ideal ⟨ρ ⁻¹ᵁ (U a).val, (U a).property.preimage ρ⟩) :
    ∃ (Y : Scheme.{u}) (m : Y ⟶ T) (s : C ⟶ Y),
      IsClosedImmersion m ∧ Flat (m ≫ p) ∧ IsPullback j s ρ m := by
  let K := glueAffineIdeals (fun a => (U a).property) I
  have hKa (a : J) : K.ideal (U a) = I a := ideal_glueAffineIdeals_self hc a
  let V (a : J) : K.subscheme.affineOpens :=
    ⟨K.subschemeι ⁻¹ᵁ (U a).val, (U a).property.preimage K.subschemeι⟩
  have hV : ⨆ a, (V a).val = ⊤ := K.subschemeι.iSup_preimage_eq_top hU
  have hf : Flat (K.subschemeι ≫ p) := by
    apply HasRingHomProperty.of_iSup_eq_top (P := @Flat) V hV
    intro a
    have he : (K.subschemeι ≫ p).appLE ⊤ (V a).val le_top =
        p.appLE ⊤ (U a).val le_top ≫ K.subschemeι.app (U a).val := by
      have he := (Scheme.Hom.appLE_comp_appLE K.subschemeι p ⊤ (U a).val
        (K.subschemeι ⁻¹ᵁ (U a).val) le_top le_rfl).symm
      rw [Scheme.Hom.appLE_eq_app K.subschemeι] at he
      exact he
    rw [he, K.subschemeι_app (U a), ← Category.assoc, CommRingCat.hom_comp, CommRingCat.hom_comp]
    have hfa : ((Ideal.Quotient.mk (K.ideal (U a))).comp (p.appLE ⊤ (U a).val le_top).hom).Flat := by
      rw [hKa]
      exact hflat a
    exact hfa.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _))
  let V₀ (a : J) : T₀.affineOpens := ⟨ρ ⁻¹ᵁ (U a).val, (U a).property.preimage ρ⟩
  have hV₀ : ⨆ a, (V₀ a).val = ⊤ := ρ.iSup_preimage_eq_top hU
  have hK₀ (a : J) : (K.comap ρ).ideal (V₀ a) = j.ker.ideal (V₀ a) := by
    change (K.comap ρ).ideal ⟨ρ ⁻¹ᵁ (U a).val, (U a).property.preimage ρ⟩ = _
    rw [ideal_comap_of_isAffineHom K ρ (U a), hKa]
    exact hred a
  have hk : K.comap ρ = j.ker :=
    le_antisymm (Scheme.IdealSheafData.le_of_iSup_eq_top V₀ hV₀ fun a => (hK₀ a).le)
      (Scheme.IdealSheafData.le_of_iSup_eq_top V₀ hV₀ fun a => (hK₀ a).ge)
  let r : pullback ρ K.subschemeι ⟶ T₀ := pullback.fst ρ K.subschemeι
  have hr : r.ker = j.ker := by
    change (pullback.fst ρ K.subschemeι).ker = j.ker
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, K.ker_subschemeι, hk]
  let : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion (pullback.fst ρ K.subschemeι))
  let e := IsClosedImmersion.lift r j hr.le
  have he : e ≫ r = j := IsClosedImmersion.lift_fac r j hr.le
  have : IsIso e := IsClosedImmersion.isIso_of_ker_eq j r e he hr.symm
  let s := e ≫ pullback.snd ρ K.subschemeι
  exact ⟨K.subscheme, K.subschemeι, s, inferInstance, hf,
    IsPullback.of_iso_pullback ⟨by
      calc
        j ≫ ρ = (e ≫ r) ≫ ρ := congrArg (· ≫ ρ) he.symm
        _ = e ≫ (r ≫ ρ) := Category.assoc _ _ _
        _ = e ≫ (pullback.snd ρ K.subschemeι ≫ K.subschemeι) :=
          congrArg (e ≫ ·) pullback.condition
        _ = s ≫ K.subschemeι := (Category.assoc _ _ _).symm⟩
      (asIso e) he rfl⟩

#print axioms exists_flat_closed_image_glued

end HartshorneC.WittCurve
