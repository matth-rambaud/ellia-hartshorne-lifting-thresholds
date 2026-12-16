module

public import HartshorneC.IncidenceAbelGlue
public import HartshorneC.IncidenceAbelOverlap

/-!
# From an invertible module lift to a flat closed lift

A Cartier divisor with fibre cohomology dimensions `(1, 0)` lifts as a flat closed subscheme
whenever its invertible module lifts. The proof lifts the canonical section on each affine
base open and glues the zero schemes by uniqueness on the overlaps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors (divisorSheaf IsEffectiveCartierDivisor)
open Stacks.FibreCohomology (fibreCohomology)

namespace HartshorneC.IncidenceAbel

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Lift a Cartier divisor from an integral-fibre family with fibre cohomology dimensions
`(1, 0)` once its invertible module lifts. -/
theorem exists_flat_divisor_lift_of_fibreCohomology {S S₀ Y Y₀ : Scheme.{u}}
    {f : Y ⟶ S} {f₀ : Y₀ ⟶ S₀} {b : S₀ ⟶ S} {r : Y₀ ⟶ Y} (hsq : IsPullback r f₀ f b)
    [IsClosedImmersion b] (hb : Function.Surjective b) [IsLocallyNoetherian S] [S.IsSeparated]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hCover : ∀ U : S.affineOpens, ∃ V : Stacks.TwoAffineCech.Cover.{u} → (f ⁻¹ᵁ U.val).toScheme.Opens,
      ⊤ = ⨆ i, V i ∧ ∀ i, IsAffineOpen (V i))
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    (D₀ : Y₀.IdealSheafData) [IsEffectiveCartierDivisor D₀]
    (e : divisorSheaf D₀ ≅ (Scheme.Modules.pullback r).obj L)
    (hIntegral₀ : ∀ x₀, IsIntegral (f₀.fiber x₀))
    (hCartier₀ : ∀ x₀, IsEffectiveCartierDivisor (D₀.comap (f₀.fiberι x₀)))
    (hH0 : ∀ x₀ : S₀, Module.finrank (S₀.residueField x₀)
      (fibreCohomology f₀ (divisorSheaf D₀) x₀ 0) = 1)
    (hH1 : ∀ x₀ : S₀, Module.finrank (S₀.residueField x₀)
      (fibreCohomology f₀ (divisorSheaf D₀) x₀ 1) = 0) :
    ∃ D : Y.IdealSheafData, D.comap r = D₀ ∧ Flat (D.subschemeι ≫ f) := by
  classical
  have hsection (U : S.affineOpens) : ∃ s : Γ(affineModule f L U, ⊤),
      (Stacks.Divisors.zeroScheme _ _ s).comap (affineComparison f f₀ b r hsq U) =
        D₀.comap (f₀ ⁻¹ᵁ (affinePreimage b U).val).ι := by
    obtain ⟨V, hV, hVaff⟩ := hCover U
    exact exists_affineSection_lift hsq hb L D₀ e hH1 U V hV hVaff
  choose s hs using hsection
  let O (U : S.affineOpens) := f ⁻¹ᵁ U.val
  let O₀ (U : S.affineOpens) := f₀ ⁻¹ᵁ (affinePreimage b U).val
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers S.affineOpens
    (fun U => (O U).toScheme) (fun U => (O U).ι) (fun y => by
      obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (show f y ∈ (⊤ : S.Opens) from trivial)
      exact ⟨⟨U, hU⟩, ⟨y, hy⟩, rfl⟩)
  let D (U : S.affineOpens) := Stacks.Divisors.zeroScheme (O U).toScheme (affineModule f L U) (s U)
  let I (U V : S.affineOpens) : S.affineOpens :=
    ⟨U.val ⊓ V.val, (show IsAffineOpen U.val from U.property).inf V.property⟩
  let a (U V : S.affineOpens) : (O (I U V)).toScheme ⟶ (O U).toScheme :=
    affineInclusion f inf_le_left
  let c (U V : S.affineOpens) : (O (I U V)).toScheme ⟶ (O V).toScheme :=
    affineInclusion f inf_le_right
  have hOverlap (U V : S.affineOpens) : IsPullback (a U V) (c U V) (O U).ι (O V).ι := by
    have heq : O (I U V) = O U ⊓ O V := Scheme.Hom.preimage_inf f
    exact (isPullback_opens_inf (O U) (O V)).of_iso (Y.isoOfEq heq.symm) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp [a])
      (by simp [c]) (by simp) (by simp)
  refine exists_flat_ideal_lift_of_openCover f r D₀ 𝒰 D a c hOverlap ?_ ?_
    (fun U => (O₀ U).ι) (affineComparison f f₀ b r hsq)
    (isPullback_affineComparison_opens f f₀ b r hsq) hs
  · intro U V
    let W := I U V
    let l : W.val ≤ U.val := inf_le_left
    let m : W.val ≤ V.val := inf_le_right
    obtain ⟨C, hC, hCaff⟩ := hCover W
    let fW := affineRestriction f W
    let LW := affineModule f L W
    have : IsNoetherianRing Γ(S, W.val) := IsLocallyNoetherian.component_noetherian W
    have : IsProper fW := MorphismProperty.of_isPullback (isPullback_affineRestriction f W) ‹IsProper f›
    have : Flat fW := MorphismProperty.of_isPullback (isPullback_affineRestriction f W) ‹Flat f›
    have h1 := finrank_affineModule_of_reduction hsq hb L D₀ e 1 0 hH1 W
    have h0 := finrank_affineModule_of_reduction hsq hb L D₀ e 0 1 hH0 W
    let sU := affineSectionRestrict L l (s U)
    let sV := affineSectionRestrict L m (s V)
    have hsU := zeroScheme_affineSectionRestrict_comap hsq L l (s U) D₀ (hs U)
    have hsV := zeroScheme_affineSectionRestrict_comap hsq L m (s V) D₀ (hs V)
    exact (zeroScheme_affineSectionRestrict L l (s U)).symm.trans
      ((zeroScheme_eq_of_fibreH1_H0 fW C hC hCaff LW h1 h0 sU sV
        (affineSection_fibre_ne_zero hsq hb L D₀ hIntegral₀ hCartier₀ W sU hsU)
        (affineSection_fibre_ne_zero hsq hb L D₀ hIntegral₀ hCartier₀ W sV hsV)).trans
        (zeroScheme_affineSectionRestrict L m (s V)))
  · intro U
    let fU := affineRestriction f U
    have hsqU := isPullback_affineRestriction f U
    have : Flat fU := MorphismProperty.of_isPullback hsqU ‹Flat f›
    have : LocallyOfFinitePresentation fU := MorphismProperty.of_isPullback hsqU
      ‹LocallyOfFinitePresentation f›
    have (x : Spec Γ(S, U.val)) : IsIntegral (fU.fiber x) := by
      have hU : IsAffineOpen U.val := U.property
      have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
      have : IsIntegral (f.fiber (hU.fromSpec x)) :=
        isIntegral_fibre_of_surjective_closedImmersion hsq hb hIntegral₀ _
      exact isIntegral_fibre_of_isIso_residueFieldMap hsqU x
    have hrel := Stacks.AbelMap.isRelativeEffectiveCartierDivisor_zeroScheme (affineModule f L U)
      fU (s U) (affineSection_fibre_ne_zero hsq hb L D₀ hIntegral₀ hCartier₀ U (s U) (hs U))
    have : Flat ((D U).subschemeι ≫ fU) := hrel.2
    have hU : IsAffineOpen U.val := U.property
    have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
    have hcomp : (O U).ι ≫ f = fU ≫ hU.fromSpec := hsqU.w
    change Flat ((D U).subschemeι ≫ (O U).ι ≫ f)
    rw [hcomp, ← Category.assoc]
    infer_instance

#print axioms exists_flat_divisor_lift_of_fibreCohomology

end HartshorneC.IncidenceAbel
