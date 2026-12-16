module

public import HartshorneC.OddBaseReduction

/-! A conormal section on the special fibre lifts its Cartier line bundle. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors

namespace HartshorneC.OddSplit

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {A k : Type} [CommRing A] [Field k] [Subsingleton (Spec (CommRingCat.of A))]
  {red : A →+* k} {X X₀ : Scheme} {f : X ⟶ Spec (.of A)}
  {f₀ : X₀ ⟶ Spec (.of k)} {r : X₀ ⟶ X}
  (h : IsPullback r f₀ f (Spec.map (CommRingCat.ofHom red)))
  (hq : Function.Surjective red) (hsq : RingHom.ker red ^ 2 = ⊥)
  [Flat f] [LocallyOfFinitePresentation f] [IsClosedImmersion r]

include h hq hsq in
theorem relativeCartier_of_special_section (D : X₀.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D)
    (σ : closedConormal D.subschemeι ⟶ closedConormal (D.subschemeι ≫ r))
    (hs : σ ≫ intrinsicConormalReduction r D = 𝟙 _) :
    ∃ D' : X.IdealSheafData,
      D'.comap r = D ∧ IsRelativeEffectiveCartierDivisor f D' := by
  obtain ⟨s, hs'⟩ := (conormalReduction_splits_iff r D).mpr ⟨σ, hs⟩
  have hr : Function.Surjective r := by
    intro x
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback h x (IsLocalRing.closedPoint k)
      (Subsingleton.elim _ _)
    exact ⟨z, hz⟩
  let K := (D.subschemeι ≫ r).ker
  let a := closedConormalQuotient (D.subschemeι ≫ r)
  let ρ := conormalReduction r D
  have hc : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      Nonempty (AffineConormalChart r K D a ρ U) := by
    intro x
    obtain ⟨U, g, hx, hg⟩ := exists_affineChart_special_equation r hr D hD x
    exact ⟨U, hx, ⟨affineConormalChartOfSpecialEquation r D ρ
      (squareZero_specialization h hq hsq) U g hg (conormalReduction_app r D U)⟩⟩
  let D' := conormalLiftIdeal K a ρ s
  have hcomap : D'.comap r = D := conormalLiftIdeal_comap r K D a ρ s hs' hc
  refine ⟨D', hcomap, isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres
    f D' ?_ (cartier_on_allFibres_of_cartier_specialFibre red hq h D' (hcomap.symm ▸ hD))⟩
  intro x
  obtain ⟨U, hx, ⟨c⟩⟩ := hc x
  obtain ⟨F, -, hF⟩ := exists_equation_of_affineConormalChart r K D a ρ s hs' U c
  refine ⟨U, hx, ?_⟩
  unfold D'
  rw [hF]
  infer_instance

include h hq hsq in
theorem lineLift_of_special_section (D : X₀.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D)
    (σ : closedConormal D.subschemeι ⟶ closedConormal (D.subschemeι ≫ r))
    (hs : σ ≫ intrinsicConormalReduction r D = 𝟙 _)
    {L : X₀.Modules} (e : invertibleSheaf' D ≅ L) :
    ∃ M : X.Modules, SheafOfModules.IsInvertible _ _ M ∧
      Nonempty ((Scheme.Modules.pullback r).obj M ≅ L) := by
  obtain ⟨D', hred, hrel⟩ := relativeCartier_of_special_section h hq hsq D hD σ hs
  have : IsEffectiveCartierDivisor D' := hrel.1
  have : IsPullbackDefined r D' := by
    change IsEffectiveCartierDivisor (D'.comap r)
    rwa [hred]
  exact ⟨invertibleSheaf' D', invertibleSheaf_isInvertible D',
    ⟨invertibleSheafPullbackIso r D' ≪≫ eqToIso (congrArg invertibleSheaf' hred) ≪≫ e⟩⟩

#print axioms lineLift_of_special_section

end HartshorneC.OddSplit
