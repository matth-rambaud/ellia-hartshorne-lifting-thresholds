module

public import HartshorneC.IncidenceOddProjectionGeneric
public import HartshorneC.DivisorOddDerivativeInitial
public import HartshorneC.DivisorOddDerivativeFirstJets

/-! Initial pencil and jet separation on one high power. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.InvertibleStalk Stacks.Bertini

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- One high ample power simultaneously supports a smooth transverse pencil,
the complete first-jet system, and the second-jet systems vanishing at each
possible chosen point of the pencil. -/
theorem exists_eventually_projection_pencil_with_jets
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f]
    (H : X.Modules) [IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := tensorPowModule X H (n : ℤ)
      Scheme.Modules.IsAmple X L ∧
      (∀ x : X, ∃ t : Γ(L, ⊤), x ∈ nvOpen L t) ∧
      ∃ (s₀ s₁ : Γ(L, ⊤)) (x₀ : X),
        IsClosed ({x₀} : Set X) ∧ x₀ ∈ nvOpen L s₀ ∧ x₀ ∉ nvOpen L s₁ ∧
        SmoothOfRelativeDimension 1 ((zeroScheme X L s₀).subschemeι ≫ f) ∧
        SmoothOfRelativeDimension 1 ((zeroScheme X L s₁).subschemeι ≫ f) ∧
        (let C := zeroScheme X L s₀
         let D := zeroScheme X L s₁
         SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) ∧
        Function.Surjective ((completeSectionFamily f L).evalVector x₀) ∧
        (∀ (x : X), IsClosed ({x} : Set X) → x₀ ≠ x →
          ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (w : X.presheaf.stalk x),
            ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
              stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3) := by
  obtain ⟨N₀, hN₀⟩ := exists_eventually_smooth_transverse_sections f H hH
  obtain ⟨N₁, hN₁⟩ := exists_eventually_completeSectionFamily_generates_and_surjective_evalVector f H hH
  obtain ⟨N₂, hN₂⟩ := exists_eventually_complete_second_jets_vanishing_at_closedPoint f H hH
  let M := max N₀ (max N₁ N₂)
  refine ⟨max 1 M.toNat, fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left _ _).trans hn
  have hnM : M ≤ (n : ℤ) := by
    have hn' : M.toNat ≤ n := (le_max_right _ _).trans hn
    omega
  have h₀ : N₀ ≤ (n : ℤ) := (le_max_left _ _).trans hnM
  have h₁ : N₁ ≤ (n : ℤ) := ((le_max_left N₁ N₂).trans (le_max_right N₀ _)).trans hnM
  have h₂ : N₂ ≤ (n : ℤ) := ((le_max_right N₁ N₂).trans (le_max_right N₀ _)).trans hnM
  let L := tensorPowModule X H (n : ℤ)
  let A := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  have hL : Scheme.Modules.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).mp
    (Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple H n hn₁ A)
  obtain ⟨⟨hgen, hjet₁⟩, -⟩ := hN₁ n h₁
  obtain ⟨s₀, s₁, x₀, -, -, hx₀, ha, hb, hC, hD, hcut⟩ := hN₀ n h₀
  refine ⟨hL, ?_, s₀, s₁, x₀, hx₀, ha, hb, hC, hD, hcut, hjet₁ x₀ hx₀, ?_⟩
  · intro x
    exact exists_mem_nvCover_of_generatesStalks (completeSectionFamily f L).sectionOf hgen x
  · exact fun x hx hne => hN₂ n h₂ x₀ x hx₀ hx hne

#print axioms exists_eventually_projection_pencil_with_jets

end HartshorneC
