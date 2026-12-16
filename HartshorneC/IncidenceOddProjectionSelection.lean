module

public import HartshorneC.IncidenceOddProjectionBoundaryDerivative

/-! Simultaneous choices of the two remaining coordinates of a projection. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory TopologicalSpace
open Stacks.Bertini Stacks.ProjectiveFromSections

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Two parameters can satisfy all the projection's linear avoidance
conditions while cutting out a smooth zero-dimensional scheme on the
open where the first coordinate is smooth. -/
theorem exists_projection_sections_of_jet_and_boundary_conditions
    (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k] [FiniteDimensional D.k D.V]
    [NoetherianSpace D.X]
    (x₀ : D.X) (hx₀ : IsClosed ({x₀} : Set D.X))
    (s₀ s₁ : Γ(D.L, ⊤))
    (h₀ : x₀ ∈ Stacks.Ample.nonvanishingLocus D.L s₀)
    (h₁ : x₀ ∉ Stacks.Ample.nonvanishingLocus D.L s₁)
    (hvan : ∀ v, x₀ ∉ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v))
    (hgen : ∀ y : D.X, y ≠ x₀ → ∃ v, y ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v))
    (hdim : topologicalKrullDim (zeroScheme D.X D.L s₁).subscheme ≤ 1)
    {B : Type} [Finite B] (base : B → D.X) (hb : ∀ b, base b ≠ x₀)
    {I : Type} [Finite I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, Algebra D.k (K i)]
    (e : ∀ i, D.V →ₗ[D.k] (Fin 2 → K i)) (he : ∀ i, Function.Surjective (e i))
    {W : Type} [AddCommGroup W] [Module D.k W] (e₀ : D.V →ₗ[D.k] W) (he₀ : e₀ ≠ 0)
    {Y T : Scheme} (j : Y ⟶ T) [IsClosedImmersion j] [NoetherianSpace Y]
    (q : T ⟶ Spec (.of D.k)) [SmoothOfRelativeDimension 1 (j ≫ q)]
    (θ : D.V →ₗ[D.k] globalSections D.k q T.unitModule)
    (ht : ∀ x : T, IsClosed ({x} : Set T) → ∀ a : T.presheaf.stalk x,
      ∃ v, (T.presheaf.Γgerm x).hom (θ v) - a ∈
        IsLocalRing.maximalIdeal (T.presheaf.stalk x) ^ 3)
    (hdY : topologicalKrullDim Y ≤ 1)
    {U S : Scheme} (g : U ⟶ S) [SmoothOfRelativeDimension 1 g]
    (p : S ⟶ Spec (.of D.k)) [SmoothOfRelativeDimension 2 (g ≫ p)]
    [QuasiCompact (g ≫ p)]
    (ψ : D.V →ₗ[D.k] globalSections D.k (g ≫ p) U.unitModule)
    (h₂ : IsUnit (2 : D.k)) (u : U) (hu : IsClosed ({u} : Set U))
    (hjets : ∀ x : U, IsClosed ({x} : Set U) → ∀ a : U.presheaf.stalk x,
      ∃ v : D.V, (U.presheaf.Γgerm x).hom (ψ v) - a ∈
        IsLocalRing.maximalIdeal (U.presheaf.stalk x) ^ 3) :
    ∃ (v w : D.V),
      let σ : Fin 4 → Γ(D.L, ⊤) := Fin.cons s₀ ![s₁, D.sectionOf v, D.sectionOf w]
      let θY : D.V →ₗ[D.k] globalSections D.k ((j ≫ q) ≫ 𝟙 _) Y.unitModule :=
        Category.comp_id (j ≫ q) ▸ (appTopFunctionsLinear j q).comp θ
      let F := relativeDerivativeFamily (j ≫ q) (𝟙 _) θY
      let G := relativeDerivativeFamily g p ψ
      let C := G.divisor v
      let E := (G.divisor w).comap C.subschemeι
      ∃ hσ : GeneratesStalks σ,
        ((projectionOfSections D.toBase σ hσ).base ⁻¹'
          {projectionOfSections D.toBase σ hσ x₀} = {x₀}) ∧
        (∀ b, base b ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v)) ∧
        (∀ i, e i v 0 * e i w 1 - e i v 1 * e i w 0 ≠ 0) ∧ e₀ v ≠ 0 ∧
        (∀ y : Y, y ∈ Stacks.Ample.nonvanishingLocus F.L (F.sectionOf v) ∨
          y ∈ Stacks.Ample.nonvanishingLocus F.L (F.sectionOf w)) ∧
        SmoothOfRelativeDimension 1 (C.subschemeι ≫ g ≫ p) ∧
        SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ g ≫ p) := by
  dsimp only
  let θY : D.V →ₗ[D.k] globalSections D.k ((j ≫ q) ≫ 𝟙 _) Y.unitModule :=
    Category.comp_id (j ≫ q) ▸ (appTopFunctionsLinear j q).comp θ
  let F := relativeDerivativeFamily (j ≫ q) (𝟙 _) θY
  let : NoetherianSpace F.X := inferInstanceAs (NoetherianSpace Y)
  have hF : F.Generates := generates_relativeDerivativeFamily_on_closed_curve j q θ h₂ ht
  have hboundary := exists_sections_curve_avoidance_constraints F hdY hF
  have hsingleton := exists_singleton_projection_constraints D x₀ hx₀ s₀ s₁
    h₀ h₁ hvan hgen hdim
  have hbase := exists_sections_finite_nonvanishing_constraints D base (fun b => hgen _ (hb b))
  have hrank := exists_rankTwo_avoidance_constraints K e he
  have hxrank := exists_linear_evaluation_avoidance_constraints (fun _ : Unit => W)
    (fun _ => e₀) (fun _ => he₀)
  obtain ⟨ι, hι, ℓ, hℓ, havoid⟩ :=
    merge_sequential_avoidance_constraints hsingleton
      (merge_sequential_avoidance_constraints hbase
        (merge_sequential_avoidance_constraints
          (show ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → D.V →ₗ[D.k] D.k),
            (∀ i, ℓ i ≠ 0) ∧ ∀ v, (∀ i, ℓ i v ≠ 0) →
            ∃ (κ : Type) (_ : Finite κ) (m : κ → D.V →ₗ[D.k] D.k),
              (∀ j, m j ≠ 0) ∧ ∀ w, (∀ j, m j w ≠ 0) →
                ∀ i, e i v 0 * e i w 1 - e i v 1 * e i w 0 ≠ 0 from by
              obtain ⟨ℓ, hℓ, h⟩ := hrank
              exact ⟨I, inferInstance, ℓ, hℓ, fun v hv => by
                obtain ⟨m, hm, h'⟩ := h v hv
                exact ⟨I, inferInstance, m, hm, h'⟩⟩)
          (merge_sequential_avoidance_constraints hxrank hboundary)))
  let P (v w : D.V) :=
    (let σ : Fin 4 → Γ(D.L, ⊤) := Fin.cons s₀ ![s₁, D.sectionOf v, D.sectionOf w]
     ∃ hσ : GeneratesStalks σ,
      (projectionOfSections D.toBase σ hσ).base ⁻¹'
        {projectionOfSections D.toBase σ hσ x₀} = {x₀}) ∧
    (∀ b, base b ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v)) ∧
    (∀ i, e i v 0 * e i w 1 - e i v 1 * e i w 0 ≠ 0) ∧
    (∀ _ : Unit, e₀ v ≠ 0) ∧
    (∀ y : Y, y ∈ Stacks.Ample.nonvanishingLocus F.L (F.sectionOf v) ∨
      y ∈ Stacks.Ample.nonvanishingLocus F.L (F.sectionOf w))
  obtain ⟨v, w, hC, hE, -, ht⟩ := exists_smooth_derivative_cuts_of_second_jets_with_condition
    g p ψ h₂ u hu hjets ℓ hℓ P (fun v _ hv => havoid v hv)
  obtain ⟨⟨hσ, hsingle⟩, hb', hr, hx', hy'⟩ := ht
  exact ⟨v, w, hσ, hsingle, hb', hr, hx' (), hy', hC, hE⟩

#print axioms exists_projection_sections_of_jet_and_boundary_conditions

end HartshorneC
