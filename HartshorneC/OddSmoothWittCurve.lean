module

public import HartshorneC.OddWittDivisor
public import HartshorneC.IncidenceOddProjective
public import HartshorneC.IncidenceGraphChartIntegral
public import HartshorneC.PinchCurveHighTwist
public import HartshorneC.IncidenceOddSerre
public import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.Support

/-!
# An smooth geometrically integral Cartier curve with nonsplit conormal reduction
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphTwist HartshorneC.OddGraph
open Stacks.Divisors

namespace HartshorneC.OddSplit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k
local notation "X₀" θ => product (red θ) (frobenius k p (red θ))
local notation "f₀" θ => productProjection (red θ) (frobenius k p (red θ))
local notation "X₂" θ => product θ (θ ^ p)
local notation "f₂" θ => productProjection θ (θ ^ p)
local notation "r[" θ "," hpow "]" => productSpecialization p k θ (θ ^ p) hpow

/-- For every odd prime, the fixed smooth projective Witt product contains
a nonempty smooth geometrically integral Cartier curve in its special fibre whose
conormal reduction has no section. Its associated invertible sheaf is
a positive characteristic-divisible twist of the Frobenius graph
difference. -/
theorem exists_witt_smooth_curve_no_section (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hpow : red (θ ^ p) = frobenius k p (red θ))
      (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1),
      IsProjective (f₂ θ) ∧ IsProper (f₂ θ) ∧ SmoothOfRelativeDimension 2 (f₂ θ) ∧
      IsPullback (r[θ, hpow]) (f₀ θ) (f₂ θ) (wittReductionSpec p k) ∧
      ∃ (H : (X₂ θ).Modules) (hInvH : SheafOfModules.IsInvertible _ _ H)
        (n : ℕ) (_ : 0 < n) (D : (X₀ θ).IdealSheafData),
        IsEffectiveCartierDivisor D ∧ Nonempty D.subscheme ∧
          SmoothOfRelativeDimension 1 (D.subschemeι ≫ f₀ θ) ∧
          GeometricallyIntegral (D.subschemeι ≫ f₀ θ) ∧
          Nonempty (invertibleSheaf' D ≅
            @frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ H hInvH
              ((p * n : ℕ) : ℤ)) ∧
          letI : IsClosedImmersion (r[θ, hpow]) := MorphismProperty.of_isPullback
            (P := @IsClosedImmersion) (isPullback_productSpecialization p k θ (θ ^ p) hpow).flip
            (isClosedImmersion_wittReductionSpec p k)
          ¬ ∃ s : closedConormal D.subschemeι ⟶ closedConormal (D.subschemeι ≫ r[θ, hpow]),
            s ≫ intrinsicConormalReduction (r[θ, hpow]) D = 𝟙 _ := by
  obtain ⟨θ, hpow, h₀, h₁, hproper, hsmooth, hpb, htw⟩ :=
    exists_witt_twists_no_section p k hp₂
  have : IsIntegral (X₀ θ) :=
    IncidenceGraphChart.isIntegral_frobeniusProduct p k hp₂ (red θ) h₀ h₁
  have : IsProper (f₀ θ) := (isProjective_productProjection (red θ) _).isProper
  have : SmoothOfRelativeDimension 2 (f₀ θ) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 2)).of_isPullback hpb hsmooth
  have : Smooth (f₀ θ) := SmoothOfRelativeDimension.smooth 2 _
  have hdim := smooth_dimension 2 (f₀ θ)
  obtain ⟨H, hH, hH₀, -, hamp₀⟩ := exists_ample_productSpecialization p k θ (θ ^ p) hpow
  let A := frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁
  let H₀ := (Scheme.Modules.pullback (r[θ, hpow])).obj H
  have : Stacks.Ample.IsInvertibleModule (X₀ θ) A :=
    @isInvertibleModule_of_isInvertible _ A
      (isInvertible_frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁)
  have : Stacks.Ample.IsInvertibleModule (X₀ θ) H₀ := hH₀
  obtain ⟨N, _, hN⟩ := eventually_exists_smooth_curve_of_ample_twist (f₀ θ) hdim A H₀
    ((Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr hamp₀)
  obtain ⟨D, hne, hD, hsm, hgi, ⟨e⟩⟩ := hN (p * (N + 1))
    (le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos))
  have hInvH : SheafOfModules.IsInvertible (X₂ θ).presheaf (X₂ θ).ringCatSheaf.property H := hH
  have hns := (htw H hInvH (N + 1)).2.2.2 D hD e
  exact ⟨θ, hpow, h₀, h₁, isProjective_productProjection θ (θ ^ p), hproper, hsmooth, hpb,
    H, hInvH, N + 1, Nat.succ_pos N, D, hD, hne, hsm, hgi, ⟨e⟩, hns⟩

#print axioms exists_witt_smooth_curve_no_section

end HartshorneC.OddSplit
