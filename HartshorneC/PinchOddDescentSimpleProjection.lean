module

public import HartshorneC.OddRamificationWitt
public import HartshorneC.PinchOddDescentConclusion

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph

namespace HartshorneC.OddSplit

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

local notation "K" => AlgebraicClosure (ZMod p)
local notation "W₂" => TruncatedWittVector p 2 K
local notation "red" => OddLegendre.wittReduction p K
local notation "X₀" θ => product (red θ) (frobenius K p (red θ))
local notation "f₀" θ => productProjection (red θ) (frobenius K p (red θ))
local notation "X₂" θ => product θ (θ ^ p)
local notation "r[" θ "," hpow "]" => productSpecialization p K θ (θ ^ p) hpow

/-- A liftable projection satisfying the pair dimension and ramification
conditions gives an integral prime-field space curve with no lift modulo `p²`. -/
theorem exists_primeField_integralCurve_of_simple_projection (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hpow : red (θ ^ p) = frobenius K p (red θ))
      (_ : red θ ≠ 0) (_ : red θ ≠ 1),
    ∀ (F : (X₂ θ) ⟶ P3 (.of W₂)) (F₀ : (X₀ θ) ⟶ P3 (.of K)) [IsFinite F₀],
      F₀ ≫ structureMap (.of K) = (f₀ θ) →
      r[θ,hpow] ≫ F = F₀ ≫ ambientMap (CommRingCat.ofHom red) →
      topologicalKrullDim (projectionPairOpen F₀).toScheme ≤ 1 →
      SimpleRamification F₀ →
      ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
        Nonempty C ∧ IsIntegral C ∧ IsClosedImmersion i ∧
          SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
          ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  obtain ⟨θ, hpow, h₀, h₁, h⟩ := exists_witt_curve_of_simple_projection p K hp₂
  refine ⟨θ, hpow, h₀, h₁, ?_⟩
  intro F F₀ hfin hf hF hd hr
  obtain ⟨T, t, hi, hc, hs, hn⟩ := h F F₀ hf hF hd hr
  exact OddGrid.exists_primeField_integralCurve_no_zmod_square p K t hn

#print axioms exists_primeField_integralCurve_of_simple_projection

end HartshorneC.OddSplit
