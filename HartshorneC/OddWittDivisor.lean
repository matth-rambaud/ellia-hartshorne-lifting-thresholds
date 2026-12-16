module

public import HartshorneC.OddBaseCartier
public import HartshorneC.OddWittDescent
public import HartshorneC.PinchOddGraphTwistConnection

/-! A nonsplit conormal sequence for every effective divisor of a given class. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphTwist HartshorneC.OddGraph
open Stacks.Divisors

namespace HartshorneC.OddSplit



set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k
local notation "X₀" θ => product (red θ) (frobenius k p (red θ))
local notation "f₀" θ => productProjection (red θ) (frobenius k p (red θ))
local notation "X₂" θ => product θ (θ ^ p)
local notation "f₂" θ => productProjection θ (θ ^ p)
local notation "r[" θ "," hpow "]" => productSpecialization p k θ (θ ^ p) hpow

private theorem flat_smooth_map {X Y : Scheme} (g : X ⟶ Y) [Smooth g] : Flat g := inferInstance

private theorem lfp_smooth_map {X Y : Scheme} (g : X ⟶ Y) [Smooth g] : LocallyOfFinitePresentation g := inferInstance

/-- On the fixed product the conormal reduction of any effective Cartier
representative of any of these twists has no right inverse. -/
theorem exists_witt_twists_no_section (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hpow : red (θ ^ p) = frobenius k p (red θ))
      (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1),
      IsProper (f₂ θ) ∧ SmoothOfRelativeDimension 2 (f₂ θ) ∧
      IsPullback (r[θ, hpow]) (f₀ θ) (f₂ θ) (wittReductionSpec p k) ∧
      ∀ (H : (X₂ θ).Modules) (hInvH : SheafOfModules.IsInvertible _ _ H) (n : ℕ),
        let L := @frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ H hInvH
          ((p * n : ℕ) : ℤ)
        SheafOfModules.IsInvertible _ _ L ∧ Nonempty (ModuleConnection (f₀ θ) L) ∧
          (¬ ∃ M : (X₂ θ).Modules, SheafOfModules.IsInvertible _ _ M ∧
            Nonempty ((Scheme.Modules.pullback (r[θ, hpow])).obj M ≅ L)) ∧
          ∀ (D : (X₀ θ).IdealSheafData), IsEffectiveCartierDivisor D →
            (invertibleSheaf' D ≅ L) →
            letI : IsClosedImmersion (r[θ, hpow]) := MorphismProperty.of_isPullback
              (P := @IsClosedImmersion)
              (isPullback_productSpecialization p k θ (θ ^ p) hpow).flip
              (isClosedImmersion_wittReductionSpec p k)
            ¬ ∃ s : closedConormal D.subschemeι ⟶ closedConormal (D.subschemeι ≫ r[θ, hpow]),
              s ≫ intrinsicConormalReduction (r[θ, hpow]) D = 𝟙 _ := by
  obtain ⟨θ, hpow, h₀, h₁, hproper, hsmooth, hpb, htw⟩ :=
    PinchOdd.exists_frobeniusGraphTwist_connection_nonlift p k hp₂
  refine ⟨θ, hpow, h₀, h₁, hproper, hsmooth, hpb, ?_⟩
  intro H hH n
  obtain ⟨hInv, hconn, hn⟩ := htw H hH n
  refine ⟨hInv, hconn, hn, ?_⟩
  intro D hD e
  have : IsClosedImmersion (r[θ, hpow]) := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) hpb.flip (isClosedImmersion_wittReductionSpec p k)
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  let : Subsingleton (Spec (CommRingCat.of W₂)) := subsingleton_spec_witt p k
  let : SmoothOfRelativeDimension 2 (f₂ θ) := hsmooth
  let : Smooth (f₂ θ) := SmoothOfRelativeDimension.smooth 2 _
  let : Flat (f₂ θ) := flat_smooth_map _
  let : LocallyOfFinitePresentation (f₂ θ) := lfp_smooth_map _
  rintro ⟨s, hs⟩
  exact hn (lineLift_of_special_section hpb (OddLegendre.wittReduction_surjective p k)
    (witt_ker_square p k) D hD s hs e)

#print axioms exists_witt_twists_no_section

end HartshorneC.OddSplit
