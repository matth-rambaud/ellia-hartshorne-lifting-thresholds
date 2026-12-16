module

public import HartshorneC.IncidenceOddProjectionGeneric
public import HartshorneC.OddProjectionWitt
public import HartshorneC.OddProjectionInterior
public import HartshorneC.DivisorOddDerivativeRankConstraints

/-! A four-section projection with simultaneous control on the two charts. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.InvertibleStalk Stacks.Bertini
open Stacks.ImmersionEvaluationSurjective
open HartshorneC.OddSplit

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace OddSplit
def PencilSupply (k : Type) [Field k] [IsAlgClosed k] : Prop :=
  ∀ {X : Scheme} [IsIntegral X] [NoetherianSpace X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f]
    {L : X.Modules} [IsInvertibleModule X L] [L.IsCoherent]
    (hL : Scheme.Modules.IsAmple X L)
    (s₀ s₁ : Γ(L, ⊤)) (x₀ : X) (hx₀ : IsClosed ({x₀} : Set X))
    (h₀ : x₀ ∈ nvOpen L s₀) (h₁ : x₀ ∉ nvOpen L s₁)
    (hgen : ∀ x : X, ∃ t : Γ(L, ⊤), x ∈ nvOpen L t)
    [SmoothOfRelativeDimension 1 ((zeroScheme X L s₀).subschemeι ≫ f)]
    [SmoothOfRelativeDimension 1 ((zeroScheme X L s₁).subschemeι ≫ f)]
    (hcut : let C := zeroScheme X L s₀
            let D := zeroScheme X L s₁
            SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f))
    (hjet₀ : Function.Surjective ((completeSectionFamily f L).evalVector x₀))
    (hfixed : sectionCotangentCoordinates f hx₀ h₀ s₁ ≠ 0)
    (hjets : ∀ (x : X), IsClosed ({x} : Set X) → x₀ ≠ x →
      ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (w : X.presheaf.stalk x),
        ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
          stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3)
    (_ : IsUnit (2 : k)),
    ∃ (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s) (x : X),
        let F := projectionOfSections f s hs
        IsClosed ({x} : Set X) ∧ IsFinite F ∧ UnramifiedAt F x ∧
          F.base ⁻¹' {F x} = {x} ∧ SimpleRamification F
end OddSplit
end HartshorneC
