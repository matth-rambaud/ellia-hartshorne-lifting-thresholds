module

public import HartshorneC.DivisorConnectionObstruction
public import HartshorneC.PinchOddConnectionTensor

/-! Connections on the characteristic-divisible twists of the nonliftable graph bundle. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphTwist HartshorneC.OddGraph
open Stacks.Ample

namespace HartshorneC.PinchOdd

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k
local notation "X₀" θ => product (red θ) (frobenius k p (red θ))
local notation "f₀" θ => productProjection (red θ) (frobenius k p (red θ))
local notation "X₂" θ => product θ (θ ^ p)
local notation "f₂" θ => productProjection θ (θ ^ p)
local notation "r[" θ "," hpow "]" => productSpecialization p k θ (θ ^ p) hpow

/-- On one smooth proper Witt product every lifted line bundle gives arbitrarily high
characteristic-divisible twists of the graph difference. These twists are invertible, carry
connections, and admit no invertible lift on that same product. -/
theorem exists_frobeniusGraphTwist_connection_nonlift (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hpow : red (θ ^ p) = frobenius k p (red θ))
      (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1),
      IsProper (f₂ θ) ∧ SmoothOfRelativeDimension 2 (f₂ θ) ∧
      IsPullback (r[θ, hpow]) (f₀ θ) (f₂ θ) (wittReductionSpec p k) ∧
      ∀ (H : (X₂ θ).Modules) (hInvH : SheafOfModules.IsInvertible _ _ H) (n : ℕ),
        let L := @frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ H hInvH
          ((p * n : ℕ) : ℤ)
        SheafOfModules.IsInvertible _ _ L ∧ Nonempty (ModuleConnection (f₀ θ) L) ∧
          (¬ ∃ M : (X₂ θ).Modules, SheafOfModules.IsInvertible _ _ M ∧
            Nonempty ((Scheme.Modules.pullback (r[θ, hpow])).obj M ≅ L)) := by
  obtain ⟨θ, hpow, h₀, h₁, hproper, hsmooth, hpb, hInvA, ⟨nabla⟩, -, hnonlift⟩ :=
    DivisorConnection.exists_frobeniusGraphDifference_connection_nonlift p k hp₂
  refine ⟨θ, hpow, h₀, h₁, hproper, hsmooth, hpb, ?_⟩
  intro H hInvH n
  let A := frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁
  let B := (Scheme.Modules.pullback (r[θ, hpow])).obj H
  let hA : IsInvertibleModule (X₀ θ) A := @isInvertibleModule_of_isInvertible _ A hInvA
  let hH : IsInvertibleModule (X₂ θ) H := @isInvertibleModule_of_isInvertible _ H hInvH
  let hB : IsInvertibleModule (X₀ θ) B :=
    @Stacks.InvertiblePullback.isInvertibleModule_pullback _ _ (r[θ, hpow]) H hH
  refine ⟨@isInvertible_frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ H hInvH
    ((p * n : ℕ) : ℤ), ⟨@twistConnection _ _ (f₀ θ) A B hA hB nabla (p * n) ?_⟩,
    hnonlift H hInvH _⟩
  intro U
  let ρ := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f₀ θ).appLE ⊤ U le_top).hom
  have hp : (p : Γ(X₀ θ, U)) = 0 := by
    rw [← map_natCast ρ p, CharP.cast_eq_zero k p, map_zero]
  rw [Nat.cast_mul, hp, zero_mul]

#print axioms exists_frobeniusGraphTwist_connection_nonlift

end HartshorneC.PinchOdd
