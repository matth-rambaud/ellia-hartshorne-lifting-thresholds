module

public import HartshorneC.IncidenceAbelSectionLift

/-! Affine base restrictions of a Cartesian square of schemes. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HartshorneC.IncidenceAbel

universe u

set_option backward.isDefEq.respectTransparency false

variable {S S₀ Y Y₀ : Scheme.{u}} (f : Y ⟶ S) (f₀ : Y₀ ⟶ S₀) (b : S₀ ⟶ S)
  (r : Y₀ ⟶ Y) (hsq : IsPullback r f₀ f b)

/-- The restriction of a family to the spectrum of the ring of an affine open. -/
abbrev affineRestriction (U : S.affineOpens) :
    (f ⁻¹ᵁ U.val).toScheme ⟶ Spec Γ(S, U.val) :=
  (f ∣_ U.val) ≫ U.property.isoSpec.hom

theorem isPullback_affineRestriction (U : S.affineOpens) :
    IsPullback (f ⁻¹ᵁ U.val).ι (affineRestriction f U) f U.property.fromSpec :=
  (isPullback_morphismRestrict f U.val).flip.of_iso (Iso.refl _) (Iso.refl _)
    U.property.isoSpec (Iso.refl _) (by simp) (by simp) (by simp)
    (by rw [Iso.refl_hom, Category.comp_id, U.property.isoSpec_hom_fromSpec])

variable [IsClosedImmersion b]

/-- The preimage of an affine open in a closed subscheme is affine. -/
abbrev affinePreimage (U : S.affineOpens) : S₀.affineOpens :=
  ⟨b ⁻¹ᵁ U.val, U.property.preimage b⟩

omit [IsClosedImmersion b] in
include hsq in
theorem affineRestriction_preimage_eq (U : S.Opens) :
    f₀ ⁻¹ᵁ (b ⁻¹ᵁ U) = r ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hsq.w]

/-- Restrict the comparison map over a closed immersion to affine base opens. -/
abbrev affineComparison (U : S.affineOpens) :
    (f₀ ⁻¹ᵁ (affinePreimage b U).val).toScheme ⟶ (f ⁻¹ᵁ U.val).toScheme :=
  r.resLE _ _ (affineRestriction_preimage_eq f f₀ b r hsq U.val).le

theorem isPullback_affineComparison_opens (U : S.affineOpens) :
    IsPullback (f₀ ⁻¹ᵁ (affinePreimage b U).val).ι (affineComparison f f₀ b r hsq U)
      r (f ⁻¹ᵁ U.val).ι := by
  refine (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
  · exact (Scheme.Hom.resLE_comp_ι _ _).symm
  · simpa only [Scheme.Opens.opensRange_ι] using
      (affineRestriction_preimage_eq f f₀ b r hsq U.val).symm

theorem isPullback_affineComparison (U : S.affineOpens) :
    IsPullback (affineComparison f f₀ b r hsq U) (affineRestriction f₀ (affinePreimage b U))
      (affineRestriction f U) (Spec.map (b.app U.val)) := by
  have hres := Scheme.Hom.isPullback_resLE hsq (US := U.val) (UT := b ⁻¹ᵁ U.val)
    (UX := f ⁻¹ᵁ U.val) (UY := f₀ ⁻¹ᵁ (b ⁻¹ᵁ U.val)) le_rfl le_rfl
    (by rw [← affineRestriction_preimage_eq f f₀ b r hsq, inf_idem])
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using
    hres.of_iso (Iso.refl _) (Iso.refl _) (affinePreimage b U).property.isoSpec
      U.property.isoSpec (by simp [affineComparison])
      (by simp [affineRestriction, Scheme.Hom.resLE_eq_morphismRestrict])
      (by simp [affineRestriction, Scheme.Hom.resLE_eq_morphismRestrict]) (by
        have hU : IsAffineOpen U.val := U.property
        have hU₀ : IsAffineOpen (b ⁻¹ᵁ U.val) := (affinePreimage b U).property
        have eq := IsAffineOpen.SpecMap_appLE_fromSpec b hU hU₀ le_rfl
        rw [Scheme.Hom.appLE_preimage_self] at eq
        rw [← cancel_mono hU.fromSpec, Category.assoc, hU.isoSpec_hom_fromSpec,
          Category.assoc, eq, ← Category.assoc, hU₀.isoSpec_hom_fromSpec,
          Scheme.Hom.resLE_comp_ι])

theorem surjective_specMap_app (hb : Function.Surjective b) (U : S.affineOpens) :
    Function.Surjective (Spec.map (b.app U.val)) := by
  have hU : IsAffineOpen U.val := U.property
  have hU₀ : IsAffineOpen (b ⁻¹ᵁ U.val) := (affinePreimage b U).property
  intro x
  obtain ⟨y, hy⟩ := hb (hU.fromSpec x)
  have hyU : y ∈ (affinePreimage b U).val := by
    change b y ∈ U.val
    have hx : hU.fromSpec x ∈ hU.fromSpec.opensRange := ⟨x, rfl⟩
    rw [IsAffineOpen.opensRange_fromSpec] at hx
    exact hy ▸ hx
  have : IsOpenImmersion hU₀.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU₀
  obtain ⟨z, hz⟩ := (show y ∈ hU₀.fromSpec.opensRange by
    rw [IsAffineOpen.opensRange_fromSpec]
    exact hyU)
  refine ⟨z, hU.fromSpec.isOpenEmbedding.injective ?_⟩
  have h := IsAffineOpen.SpecMap_appLE_fromSpec b hU hU₀ le_rfl
  rw [Scheme.Hom.appLE_preimage_self] at h
  change (Spec.map (b.app U.val) ≫ hU.fromSpec) z = hU.fromSpec x
  rw [h, Scheme.Hom.comp_apply, hz, hy]

#print axioms isPullback_affineComparison
#print axioms surjective_specMap_app

end HartshorneC.IncidenceAbel
