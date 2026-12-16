module

public import HartshorneC.IncidenceAbelFibre
public import HartshorneC.IncidenceAbelUniqueness

/-! Lift a reduced divisor locally over the affine opens of the base. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors (divisorSheaf divisorSheafGlobalSection IsEffectiveCartierDivisor)
open Stacks.FibreCohomology (fibreCohomology)

namespace HartshorneC.IncidenceAbel

universe u

set_option backward.isDefEq.respectTransparency false

variable {S S₀ Y Y₀ : Scheme.{u}} {f : Y ⟶ S} {f₀ : Y₀ ⟶ S₀} {b : S₀ ⟶ S}
  {r : Y₀ ⟶ Y} (hsq : IsPullback r f₀ f b) (hb : Function.Surjective b)
  [IsClosedImmersion b]
  (L : Y.Modules) [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
  (D₀ : Y₀.IdealSheafData) [IsEffectiveCartierDivisor D₀]
  (e : divisorSheaf D₀ ≅ (Scheme.Modules.pullback r).obj L)

/-- The pullback of a module to the preimage of an affine base open. -/
abbrev affineModule (f : Y ⟶ S) (L : Y.Modules) (U : S.affineOpens) :
    (f ⁻¹ᵁ U.val).toScheme.Modules :=
  (Scheme.Modules.pullback (f ⁻¹ᵁ U.val).ι).obj L

instance (U : S.affineOpens) : SheafOfModules.IsInvertible _ _ (affineModule f L U) :=
  Stacks.Divisors.pullback_isInvertible (f ⁻¹ᵁ U.val).ι L

omit [IsClosedImmersion b] [IsEffectiveCartierDivisor D₀] in
include hsq hb e in
/-- The fibre dimension on an affine chart of the original base can be computed on the
corresponding reduced fibres. -/
theorem finrank_affineModule_of_reduction [IsProper f] (n d : ℕ)
    (hH : ∀ x₀ : S₀, Module.finrank (S₀.residueField x₀) (fibreCohomology f₀ (divisorSheaf D₀) x₀ n) = d)
    (U : S.affineOpens) (x : Spec Γ(S, U.val)) :
    Module.finrank ((Spec Γ(S, U.val)).residueField x)
      (fibreCohomology (affineRestriction f U) (affineModule f L U) x n) = d := by
  have : Stacks.Ample.IsInvertibleModule Y L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf
      (structureSheafRing Y.toRingedSpace).property L).2 ‹_›
  have : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  obtain ⟨x₀, hx₀⟩ := hb (U.property.fromSpec x)
  have h1 := Stacks.FibreCohomology.finrank_fibreCohomology_eq_of_isPullback f L
    (f ⁻¹ᵁ U.val).ι (affineRestriction f U) U.property.fromSpec
    (isPullback_affineRestriction f U) (affineModule f L U) (Iso.refl _) x n
  have h2 := Stacks.FibreCohomology.finrank_fibreCohomology_eq_of_isPullback f L r f₀ b hsq
    (divisorSheaf D₀) e x₀ n
  rw [← hx₀] at h1
  exact h1.trans (h2.symm.trans (hH x₀))

variable (hIntegral₀ : ∀ x₀, IsIntegral (f₀.fiber x₀))
  (hCartier₀ : ∀ x₀, IsEffectiveCartierDivisor (D₀.comap (f₀.fiberι x₀)))

omit [IsEffectiveCartierDivisor D₀] in
include hb hCartier₀ hIntegral₀ in
/-- Each section on an affine base chart with the prescribed reduction is nonzero on every
fibre of that chart. -/
theorem affineSection_fibre_ne_zero (U : S.affineOpens) (s : Γ(affineModule f L U, ⊤))
    (hs : (Stacks.Divisors.zeroScheme _ _ s).comap (affineComparison f f₀ b r hsq U) =
      D₀.comap (f₀ ⁻¹ᵁ (affinePreimage b U).val).ι) :
    ∀ x, pullbackGlobalSections ((affineRestriction f U).fiberι x) (affineModule f L U) s ≠ 0 := by
  let U₀ := affinePreimage b U
  let j₀ := (f₀ ⁻¹ᵁ U₀.val).ι
  have hU₀ : IsAffineOpen U₀.val := U₀.property
  have : IsOpenImmersion hU₀.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU₀
  apply section_fibre_ne_zero_of_reduction_comap (isPullback_affineComparison f f₀ b r hsq U)
    (surjective_specMap_app b hb U) (affineModule f L U) s (D₀.comap j₀) hs
  · intro x₀
    have : IsIntegral (f₀.fiber (hU₀.fromSpec x₀)) := hIntegral₀ (hU₀.fromSpec x₀)
    exact (isIntegral_fibre_of_isIso_residueFieldMap (isPullback_affineRestriction f₀ U₀) x₀).nonempty
  · exact isEffectiveCartierDivisor_comap_fibre_of_isOpenImmersion
      (isPullback_affineRestriction f₀ U₀) D₀ hCartier₀

variable [hNoeth : IsLocallyNoetherian S] [hProper : IsProper f] [hFlat : Flat f]
variable (hH1 : ∀ x₀ : S₀, Module.finrank (S₀.residueField x₀)
  (fibreCohomology f₀ (divisorSheaf D₀) x₀ 1) = 0)

include hb e hH1 hNoeth hProper hFlat in
/-- The canonical section of the divisor on the reduction lifts over an affine base chart,
where the zero scheme of the lift restricts to the prescribed ideal. -/
theorem exists_affineSection_lift (U : S.affineOpens)
    (V : Stacks.TwoAffineCech.Cover.{u} → (f ⁻¹ᵁ U.val).toScheme.Opens)
    (hV : ⊤ = ⨆ i, V i) (hVaff : ∀ i, IsAffineOpen (V i)) :
    ∃ s : Γ(affineModule f L U, ⊤),
      (Stacks.Divisors.zeroScheme _ _ s).comap (affineComparison f f₀ b r hsq U) =
        D₀.comap (f₀ ⁻¹ᵁ (affinePreimage b U).val).ι := by
  let U₀ := affinePreimage b U
  let j := (f ⁻¹ᵁ U.val).ι
  let j₀ := (f₀ ⁻¹ᵁ U₀.val).ι
  let rU := affineComparison f f₀ b r hsq U
  let fU := affineRestriction f U
  let f₀U := affineRestriction f₀ U₀
  let LU := affineModule f L U
  have : IsNoetherianRing Γ(S, U.val) := IsLocallyNoetherian.component_noetherian U
  have : IsProper fU := MorphismProperty.of_isPullback (isPullback_affineRestriction f U) ‹IsProper f›
  have : Flat fU := MorphismProperty.of_isPullback (isPullback_affineRestriction f U) ‹Flat f›
  have hH1U := finrank_affineModule_of_reduction hsq hb L D₀ e 1 0 hH1 U
  let s₀ : Γ((Scheme.Modules.pullback r).obj L, ⊤) :=
    e.hom.app ⊤ (divisorSheafGlobalSection D₀)
  have : SheafOfModules.IsInvertible Y₀.sheaf.obj Y₀.ringCatSheaf.property
      ((Scheme.Modules.pullback r).obj L) := Stacks.Divisors.pullback_isInvertible r L
  have hD₀ : Stacks.Divisors.zeroScheme Y₀ ((Scheme.Modules.pullback r).obj L) s₀ = D₀ :=
    (Stacks.AbelMap.zeroScheme_hom_app e _).trans (Stacks.Divisors.zeroScheme_canonicalSection D₀)
  let eU : (Scheme.Modules.pullback j₀).obj ((Scheme.Modules.pullback r).obj L) ≅
      (Scheme.Modules.pullback rU).obj LU :=
    (Scheme.Modules.pullbackComp j₀ r).app L ≪≫
      (Scheme.Modules.pullbackCongr (isPullback_affineComparison_opens f f₀ b r hsq U).w).app L ≪≫
      ((Scheme.Modules.pullbackComp rU j).app L).symm
  have : SheafOfModules.IsInvertible _ _ ((Scheme.Modules.pullback j₀).obj
      ((Scheme.Modules.pullback r).obj L)) := Stacks.Divisors.pullback_isInvertible j₀ _
  have : SheafOfModules.IsInvertible _ _ ((Scheme.Modules.pullback rU).obj LU) :=
    Stacks.Divisors.pullback_isInvertible rU LU
  obtain ⟨s, hs⟩ := surjective_pullbackGlobalSections_of_fibreH1 (b.app U.val).hom
    (b.app_surjective U.val U.property) fU f₀U rU (isPullback_affineComparison f f₀ b r hsq U)
    V hV hVaff LU hH1U (eU.hom.app ⊤ (pullbackGlobalSections j₀ _ s₀))
  refine ⟨s, ?_⟩
  change (Stacks.Divisors.zeroScheme _ LU s).comap rU = D₀.comap j₀
  rw [← Stacks.Divisors.zeroScheme_pullback, hs]
  exact (Stacks.AbelMap.zeroScheme_hom_app eU _).trans
    ((Stacks.Divisors.zeroScheme_pullback j₀ _ s₀).trans (congrArg (fun I => I.comap j₀) hD₀))

#print axioms finrank_affineModule_of_reduction
#print axioms exists_affineSection_lift

end HartshorneC.IncidenceAbel
