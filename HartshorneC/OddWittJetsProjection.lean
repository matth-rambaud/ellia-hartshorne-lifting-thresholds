module

public import HartshorneC.OddWittProjection
public import HartshorneC.OddHighProjection
public import HartshorneC.IncidenceOddProjective
public import HartshorneC.OddWittDescent
public import HartshorneC.PinchOddGraphTwistConnection

/-! High twists on the Witt product and the jet criterion. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphTwist HartshorneC.OddGraph
open Stacks.Divisors

namespace HartshorneC.OddSplit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option quotPrecheck false

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k
local notation "X₀" θ => product (red θ) (frobenius k p (red θ))
local notation "f₀" θ => productProjection (red θ) (frobenius k p (red θ))
local notation "X₂" θ => product θ (θ ^ p)
local notation "f₂" θ => productProjection θ (θ ^ p)
local notation "r[" θ "," hpow "]" => productSpecialization p k θ (θ ^ p) hpow

open CategoryTheory.Abelian CategoryTheory.Limits Stacks.Ample

private theorem smallExt (X : Scheme.{0}) : HasExt.{0} X.Modules :=
  have := Scheme.Modules.hasDerivedCategory X
  hasExt_of_hasDerivedCategory X.Modules

/-- For every fixed liftable projection, the obstruction applies to every smooth
embedded representative satisfying the equation condition on a fixed subscheme.
That subscheme is finite when the differential cokernel has finite support. -/
theorem exists_witt_jet_obstruction (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hpow : red (θ ^ p) = frobenius k p (red θ))
      (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
      (H : (X₂ θ).Modules) (hH : IsInvertibleModule (X₂ θ) H),
      @Scheme.Modules.IsAmple (X₂ θ) H hH ∧
      ∀ (F : (X₂ θ) ⟶ P3 (.of W₂)) (F₀ : (X₀ θ) ⟶ P3 (.of k)),
        F₀ ≫ structureMap (.of k) = (f₀ θ) →
        r[θ, hpow] ≫ F = F₀ ≫ ambientMap (CommRingCat.ofHom red) →
        ∃ (I : (X₀ θ).IdealSheafData) (N : ℕ),
          ((SheafOfModules.supp (cokernel (projectionDifferential F₀ (structureMap (.of k))))).Finite →
            IsFinite (I.subschemeι ≫ f₀ θ)) ∧
          ∀ n : ℕ, N ≤ n →
            let L := @frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ H hH
              ((p * n : ℕ) : ℤ)
            ∃ (hL : SheafOfModules.IsInvertible _ _ L) (nabla : ModuleConnection (f₀ θ) L),
              ∀ (D : (X₀ θ).IdealSheafData) [IsEffectiveCartierDivisor D]
                (e : invertibleSheaf' D ≅ L)
                (j : D.subscheme ⟶ P3 (.of k)) [IsClosedImmersion j],
                D.subschemeι ≫ F₀ = j → Smooth (D.subschemeι ≫ f₀ θ) →
                (Scheme.Modules.pullback I.subschemeι).map
                  (@PinchOdd.cartierEquationDifferential _ _ (f₀ θ) D _ L hL nabla e.symm) = 0 →
                ¬ HasFlatEmbeddedLift j (CommRingCat.ofHom red) := by
  obtain ⟨θ, hpow, h₀, h₁, hproper, _, hpb, htw⟩ :=
    exists_witt_product_obstructed_projections p k hp₂
  obtain ⟨H, hH, hH₀, ha, ha₀⟩ := exists_ample_productSpecialization p k θ (θ ^ p) hpow
  refine ⟨θ, hpow, h₀, h₁, H, hH, ha, ?_⟩
  intro F F₀ hf hF
  let A := frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁
  let H₀ := (Scheme.Modules.pullback (r[θ, hpow])).obj H
  have : IsInvertibleModule (X₀ θ) A := isInvertible_frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁
  have : IsInvertibleModule (X₀ θ) H₀ := hH₀
  have : IsProper (f₀ θ) := MorphismProperty.of_isPullback (P := @IsProper) hpb hproper
  have := smallExt (X₀ θ)
  obtain ⟨I, N, hfin, hs⟩ := high_split (k := k) (f₀ θ) F₀ hf A H₀ ha₀ p (Fact.out : p.Prime).pos
  refine ⟨I, N, hfin, ?_⟩
  intro n hn L
  obtain ⟨hL, ⟨nabla⟩, hno⟩ := htw H hH n
  refine ⟨hL, nabla, ?_⟩
  intro D hD e j hj comm hC hjet
  obtain ⟨σ, hσ⟩ := hs n hn nabla D e j comm hC hjet
  exact hno D hD e F F₀ hF j comm σ hσ

#print axioms exists_witt_jet_obstruction

end HartshorneC.OddSplit
