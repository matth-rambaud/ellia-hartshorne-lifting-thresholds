module

public import HartshorneC.OddProjectedObstruction
public import HartshorneC.OddWittDescent
public import HartshorneC.PinchOddGraphTwistConnection

/-! Obstruction for any split projection of an effective representative. -/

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

private theorem flat_of_smooth_aux {X Y : Scheme} (g : X ⟶ Y) [Smooth g] : Flat g := inferInstance

private theorem lfp_of_smooth_aux {X Y : Scheme} (g : X ⟶ Y) [Smooth g] : LocallyOfFinitePresentation g := inferInstance

/-- The same Witt product works for all twists and all projections
that lift and split on the conormal of the chosen divisor. -/
theorem exists_witt_product_obstructed_projections (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hpow : red (θ ^ p) = frobenius k p (red θ))
      (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1),
      IsProper (f₂ θ) ∧ SmoothOfRelativeDimension 2 (f₂ θ) ∧
      IsPullback (r[θ, hpow]) (f₀ θ) (f₂ θ) (wittReductionSpec p k) ∧
      ∀ (H : (X₂ θ).Modules) (hInvH : SheafOfModules.IsInvertible _ _ H) (n : ℕ),
        let L := @frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ H hInvH
          ((p * n : ℕ) : ℤ)
        SheafOfModules.IsInvertible _ _ L ∧ Nonempty (ModuleConnection (f₀ θ) L) ∧
          ∀ (D : (X₀ θ).IdealSheafData), IsEffectiveCartierDivisor D →
            (invertibleSheaf' D ≅ L) →
            ∀ (F : (X₂ θ) ⟶ P3 (.of W₂)) (F₀ : (X₀ θ) ⟶ P3 (.of k)),
            r[θ, hpow] ≫ F = F₀ ≫ ambientMap (CommRingCat.ofHom red) →
            ∀ (j : D.subscheme ⟶ P3 (.of k)) [IsClosedImmersion j]
              (hj : D.subschemeι ≫ F₀ = j)
              (s : closedConormal D.subschemeι ⟶ closedConormal j),
            s ≫ ((Scheme.Modules.pullbackId D.subscheme).inv.app _ ≫
              closedConormalSquareMap D.subschemeι j (𝟙 _) F₀
                (hj.trans (Category.id_comp _).symm)) = 𝟙 _ →
            ¬ HasFlatEmbeddedLift j (CommRingCat.ofHom red) := by
  obtain ⟨θ, hpow, h₀, h₁, hproper, hsmooth, hpb, htw⟩ :=
    PinchOdd.exists_frobeniusGraphTwist_connection_nonlift p k hp₂
  refine ⟨θ, hpow, h₀, h₁, hproper, hsmooth, hpb, ?_⟩
  intro H hH n
  obtain ⟨hInv, hconn, hn⟩ := htw H hH n
  refine ⟨hInv, hconn, ?_⟩
  intro D hD e F F₀ hF j hjclosed hj s hs
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  let : Subsingleton (Spec (CommRingCat.of W₂)) := subsingleton_spec_witt p k
  let : SmoothOfRelativeDimension 2 (f₂ θ) := hsmooth
  let : Smooth (f₂ θ) := SmoothOfRelativeDimension.smooth 2 _
  let : Flat (f₂ θ) := flat_of_smooth_aux _
  let : LocallyOfFinitePresentation (f₂ θ) := lfp_of_smooth_aux _
  exact no_flat_projected_lift_of_split hpb (OddLegendre.wittReduction_surjective p k)
    (witt_ker_square p k) hn D hD e F F₀ hF j hj s hs

#print axioms exists_witt_product_obstructed_projections

end HartshorneC.OddSplit
