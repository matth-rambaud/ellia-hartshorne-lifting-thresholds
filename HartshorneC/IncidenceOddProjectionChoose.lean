module

public import HartshorneC.IncidenceOddProjectionPointJets

/-! Selection of the chart ratios used in the projection. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory TopologicalSpace IsLocalRing
open Stacks.Bertini Stacks.ProjectiveFromSections Stacks.Ample Stacks.InvertibleStalk

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem coe_congr_chartFunctions
    {k V : Type} [Field k] [AddCommGroup V] [Module k V] {U : Scheme}
    {f f' : U ⟶ Spec (.of k)} (hf : f = f')
    (ψ : V →ₗ[k] globalSections k f U.unitModule) (v : V) :
    (show Γ(U, ⊤) from (hf ▸ ψ : V →ₗ[k] globalSections k f' U.unitModule) v) = ψ v := by
  subst f'
  rfl

/-- After fixing the first two coordinates, choose the remaining two using
the point-vanishing system and its ratios on the two charts. -/
theorem exists_projection_sections_of_point_jets
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [NoetherianSpace X]
    (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [IsInvertibleModule X L] [L.IsCoherent]
    (x₀ : X) (hx₀ : IsClosed ({x₀} : Set X))
    (s₀ s₁ : Γ(L, ⊤))
    (h₀ : x₀ ∈ nonvanishingLocus L s₀)
    (h₁ : x₀ ∉ nonvanishingLocus L s₁)
    (hframes : ∀ (x : X), IsClosed ({x} : Set X) → ∃ t : Γ(L, ⊤), x ∈ nonvanishingLocus L t)
    (hjets : ∀ (x : X), IsClosed ({x} : Set X) → x₀ ≠ x →
      ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (w : X.presheaf.stalk x),
        ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
          stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3)
    (hdim : topologicalKrullDim (zeroScheme X L s₁).subscheme ≤ 1)
    {B : Type} [Finite B] (base : B → X) (hb : ∀ b, base b ≠ x₀)
    {I : Type} [Finite I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
    (e : ∀ i, (pointVanishingProjectionFamily f L x₀).V →ₗ[k] (Fin 2 → K i))
    (he : ∀ i, Function.Surjective (e i))
    {W : Type} [AddCommGroup W] [Module k W]
    (e₀ : (pointVanishingProjectionFamily f L x₀).V →ₗ[k] W) (he₀ : e₀ ≠ 0)
    {Y : Scheme} (j : Y ⟶ (nvOpen L s₁).toScheme) [IsClosedImmersion j]
    [NoetherianSpace Y] [SmoothOfRelativeDimension 1 (j ≫ (nvOpen L s₁).ι ≫ f)]
    (hdY : topologicalKrullDim Y ≤ 1)
    (U : X.Opens) (hU : U ≤ nvOpen L s₀) (hx₀U : x₀ ∉ U)
    {S : Scheme} (g : U.toScheme ⟶ S) [SmoothOfRelativeDimension 1 g]
    (p : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 (g ≫ p)]
    [QuasiCompact (g ≫ p)] (hgp : U.ι ≫ f = g ≫ p)
    (h₂ : IsUnit (2 : k)) (u : U.toScheme) (hu : IsClosed ({u} : Set U.toScheme)) :
    ∃ (v w : (pointVanishingProjectionFamily f L x₀).V),
      let σ : Fin 4 → Γ(L, ⊤) := Fin.cons s₀ ![s₁, v.val, w.val]
      let θ := pointVanishingProjectionChartFunctions f L x₀ s₁ (nvOpen L s₁) le_rfl
      let q := (nvOpen L s₁).ι ≫ f
      let θY := Category.comp_id (j ≫ q) ▸ (appTopFunctionsLinear j q).comp θ
      let F := relativeDerivativeFamily (j ≫ q) (𝟙 _) θY
      let ψ := hgp ▸ pointVanishingProjectionChartFunctions f L x₀ s₀ U hU
      let G := relativeDerivativeFamily g p ψ
      let C := G.divisor v
      let E := (G.divisor w).comap C.subschemeι
      ∃ hσ : GeneratesStalks σ,
        ((projectionOfSections f σ hσ).base ⁻¹' {projectionOfSections f σ hσ x₀} = {x₀}) ∧
        (∀ b, base b ∈ nonvanishingLocus L v.val) ∧
        (∀ i, e i v 0 * e i w 1 - e i v 1 * e i w 0 ≠ 0) ∧ e₀ v ≠ 0 ∧
        (∀ y : Y, y ∈ nonvanishingLocus F.L (F.sectionOf v) ∨
          y ∈ nonvanishingLocus F.L (F.sectionOf w)) ∧
        SmoothOfRelativeDimension 1 (C.subschemeι ≫ g ≫ p) ∧
        SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ g ≫ p) := by
  let D := pointVanishingProjectionFamily f L x₀
  let : FiniteDimensional D.k D.V :=
    inferInstanceAs (FiniteDimensional k (sectionVanishingSubmodule (completeSectionFamily f L) x₀))
  let : NoetherianSpace D.X := inferInstanceAs (NoetherianSpace X)
  let : IsAlgClosed D.k := inferInstanceAs (IsAlgClosed k)
  let θ := pointVanishingProjectionChartFunctions f L x₀ s₁ (nvOpen L s₁) le_rfl
  let ψ := hgp ▸ pointVanishingProjectionChartFunctions f L x₀ s₀ U hU
  have ht := pointVanishingProjectionFamily_ratio_second_jets f L x₀ hjets s₁
    (nvOpen L s₁) le_rfl (show x₀ ∉ nvOpen L s₁ from h₁)
  have hψ := pointVanishingProjectionFamily_ratio_second_jets f L x₀ hjets s₀ U hU hx₀U
  have hψ' (x : U.toScheme) (hx : IsClosed ({x} : Set U.toScheme))
      (a : U.toScheme.presheaf.stalk x) :
      ∃ v : D.V, (U.toScheme.presheaf.Γgerm x).hom (ψ v) - a ∈
        maximalIdeal (U.toScheme.presheaf.stalk x) ^ 3 := by
    obtain ⟨v, hv⟩ := hψ x hx a
    refine ⟨v, ?_⟩
    rw [show (ψ v : Γ(U.toScheme, ⊤)) =
        pointVanishingProjectionChartFunctions f L x₀ s₀ U hU v from
      coe_congr_chartFunctions hgp _ _]
    exact hv
  exact exists_projection_sections_of_jet_and_boundary_conditions D x₀ hx₀ s₀ s₁ h₀ h₁
    (pointVanishingProjectionFamily_vanishes f L x₀)
    (pointVanishingProjectionFamily_generates_off_point f L x₀ hx₀ hframes hjets) hdim
    base hb K e he e₀ he₀ j ((nvOpen L s₁).ι ≫ f) θ ht hdY g p ψ h₂ u hu hψ'

#print axioms exists_projection_sections_of_point_jets

end HartshorneC
