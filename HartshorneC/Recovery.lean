module

public import HartshorneC.RatioAtlas
public import HartshorneC.PinchGlueRecovery
public import HartshorneC.PinchExtendTwist
public import HartshorneC.DivisorDirectBertini
public import HartshorneC.DivisorUniformLabelled

/-! From the two geometric cohomology conditions to recovery of all
marked lines over the shorter truncation, for any residue extension. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open Stacks.Divisors Stacks.ProjectiveCohomology
open HartshorneC.Ratios HartshorneC.Configuration

namespace HartshorneC.LabelledSurface

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {p d : ℕ} [NeZero p] {k K : Type} [Field k] [Field K]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)

/-- Geometric inputs for the two-divisor argument. -/
def Good : Prop :=
  Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule F.unionTwist 1) ∧ F.Interpolates

set_option maxHeartbeats 600000 in
theorem recover_after_extension (η : k →+* K) {a : grading K d}
    {u : projectiveHypersurface a ⟶ projectiveHypersurface q}
    (hu : IsPullback u (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed η))
    (ha : (a : Poly K) ≠ 0) (good : (F.baseExtend η hu ha).Good) :
    BundleRecovery D η a ((Scheme.Modules.pullback u).obj (ratioModule F.leftIdeal F.rightIdeal)) := by
  intro R _ _ _ _ ρ hs π r hπ _ hr b hb g hg hcomm L hL hL₀
  let G := F.baseExtend η hu ha
  obtain ⟨hv, Q, hQ⟩ := good
  let n := Nat.succ_pos (2*r)
  let rl := truncRed ρ hr n
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom rl)) :=
    IsClosedImmersion.spec_of_surjective _ (truncRed_surjective hs hr n)
  have : IsClosedImmersion g :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hg.flip inferInstance
  let e : (Scheme.Modules.pullback g).obj L ≅ ratioModule G.leftIdeal G.rightIdeal :=
    hL₀.some ≪≫ F.differenceTwist_baseExtendIso η hu ha
  have : (projectiveHypersurface b).IsSeparated := by
    have hsep : IsSeparated (surfaceMap b) := by unfold surfaceMap; infer_instance
    constructor
    rw [← terminal.comp_from (surfaceMap b)]
    infer_instance
  obtain ⟨V,hV,H,ht,hx,hy,hinit⟩ :=
    atlas_of_ratio G.leftIdeal_cartier G.rightIdeal_cartier e hπ hs hr hg G.affine_dvd_cancel
  obtain ⟨stage⟩ := G.recover_equations (fun i => (hV i).preimage g) hx hy Q hQ hv hinit
  have hcart : IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι b) (modRed rl) :=
    hg.of_bot hcomm (isPullback_projModelToSpec _ _ 3 rl).flip
  exact D.markedLines_of_ratioStage η hπ r ρ hs hr b _ hcart V hV H stage ht
    G.leftIdeal G.rightIdeal G.leftIdeal_cartier G.rightIdeal_cartier
    (F.baseExtend_leftComponents η hu ha) (F.baseExtend_rightComponents η hu ha) hx hy

theorem fieldExtended_of_good
    (h : ∀ (K : Type) [Field K] (η : k →+* K) (a : grading K d)
      (u : projectiveHypersurface a ⟶ projectiveHypersurface q)
      (hu : IsPullback u (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed η))
      (ha : (a : Poly K) ≠ 0), (F.baseExtend η hu ha).Good) :
    FieldExtendedBundleRecovery D q (ratioModule F.leftIdeal F.rightIdeal) := by
  intro K _ η a u hu
  have ha : (a : Poly K) ≠ 0 :=
    ((MvPolynomial.map_injective η η.injective).ne F.surface.nonzero).trans_eq (map_zero _)
  exact F.recover_after_extension η hu ha (h K η a u hu ha)

end HartshorneC.LabelledSurface
