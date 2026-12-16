module

public import HartshorneC.OddGraphLine
public import HartshorneC.IncidenceAbelDivisorLift
public import HartshorneC.IncidenceAbelLegendreCover

/-!
# Nonlifting of the Frobenius graph line bundle

A lift of the graph line bundle would give a flat divisor lift by the
degree-one fibre calculation. The first projection of such a lift would
then yield a lift of the relative Frobenius, which is obstructed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ModuliEllipticCurves
open HartshorneC.IncidenceLegendre Stacks.Divisors

namespace HartshorneC.OddGraph

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- The line bundle of the relative Frobenius graph of a Legendre curve
with vanishing Hasse coefficient does not lift to the prescribed
length-two Witt product. -/
theorem legendreFrobeniusGraphLineBundle_nonlift (hp₂ : p ≠ 2) (θ θ' : W₂)
    (hθ' : red θ' = frobenius k p (red θ))
    (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
    (hH : (OddLegendre.cubic (red θ) ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (L : (product θ θ').Modules)
    [SheafOfModules.IsInvertible (product θ θ').sheaf.obj (product θ θ').ringCatSheaf.property L]
    (e : (Scheme.Modules.pullback (productSpecialization p k θ θ' hθ')).obj L ≅
      legendreFrobeniusGraphLineBundle p k (red θ)) : False := by
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  let : IsNoetherianRing W₂ := isNoetherianRing_witt p k
  let : IsClosedImmersion (wittReductionSpec p k) := isClosedImmersion_wittReductionSpec p k
  have h₀' : red θ' ≠ 0 := by
    rw [hθ']
    exact pow_ne_zero p h₀
  have h₁' : red θ' ≠ 1 := fun h =>
    h₁ ((frobenius k p).injective ((hθ'.symm.trans h).trans (map_one _).symm))
  let hθ := isElliptic_family_witt p k hp₂ θ h₀ h₁
  let hθlift' := isElliptic_family_witt p k hp₂ θ' h₀' h₁'
  let : IsProper (family θ).map := hθ.1
  let : IsProper (family θ').map := hθlift'.1
  let : SmoothOfRelativeDimension 1 (family θ').map := hθlift'.2.1
  have hNoetherian : IsLocallyNoetherian (family θ).total :=
    LocallyOfFiniteType.isLocallyNoetherian (family θ).map
  have hSeparated : (family θ).total.IsSeparated := ⟨by
    rw [← terminal.comp_from (family θ).map]
    infer_instance⟩
  let π := pullback.fst (family θ).map (family θ').map
  have hProper : IsProper π :=
    inferInstanceAs (IsProper (pullback.fst (family θ).map (family θ').map))
  let : SmoothOfRelativeDimension 1 π := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.fst (family θ).map (family θ').map))
  let : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have hFlatProjection : Flat π := inferInstance
  have hFinitePresentation : LocallyOfFinitePresentation π := inferInstance
  let b := mapFamily red θ
  have hClosed : IsClosedImmersion b :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (isPullback_specialization p k θ).flip inferInstance
  let r := productSpecialization p k θ θ' hθ'
  let G := legendreFrobeniusGraphFamily p k (red θ)
  have hG := isElliptic_legendreFrobeniusGraphFamily p k hp₂ (red θ) h₀ h₁
  let : IsSeparated G.map := @IsProper.toIsSeparated _ _ _ hG.1
  let : SmoothOfRelativeDimension 1 G.map := hG.2.1
  have hCartier : IsEffectiveCartierDivisor G.zeroDivisor :=
    PointedFamily.isEffectiveCartierDivisor_zeroDivisor G
  have hsq : IsPullback r G.map π b := isPullback_fst_productSpecialization p k θ θ' hθ'
  have hb : Function.Surjective b := surjective_mapFamily_wittReduction p k θ
  have hcoh := fibreCohomology_legendreFrobeniusGraph p k hp₂ (red θ) h₀ h₁
  obtain ⟨D, hD, hFlat⟩ := @IncidenceAbel.exists_flat_divisor_lift_of_fibreCohomology
    (family θ).total (family (red θ)).total (product θ θ') G.total
    π G.map b r hsq hClosed hb hNoetherian hSeparated hProper hFlatProjection hFinitePresentation
    (IncidenceAbel.exists_twoAffineCover_legendreProduct θ θ') L inferInstance G.zeroDivisor hCartier e.symm
    (isIntegral_fibre_of_isElliptic G hG)
    (fun t => isEffectiveCartierDivisor_zeroDivisor_comap G
      (IsPullback.of_hasPullback G.map ((family (red θ)).total.fromSpecResidueField t)))
    (fun t => (hcoh t).1) (fun t => (hcoh t).2.1)
  exact legendreFrobeniusGraph_ideal_nonlift p k hp₂ θ θ' hθ' h₀ h₁ hH D hD hFlat

/-- Every odd prime admits a smooth proper Legendre product with a smooth
proper Witt lift on which the Frobenius graph line bundle has no
invertible lift. -/
theorem exists_nonliftable_graph_lineBundle (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hθ' : red (θ ^ p) = frobenius k p (red θ)),
      (family (red θ)).IsElliptic ∧
      SheafOfModules.IsInvertible _ _ (legendreFrobeniusGraphLineBundle p k (red θ)) ∧
      IsProper (productProjection θ (θ ^ p)) ∧
      SmoothOfRelativeDimension 2 (productProjection θ (θ ^ p)) ∧
      IsPullback (productSpecialization p k θ (θ ^ p) hθ')
        (productProjection (red θ) (frobenius k p (red θ)))
        (productProjection θ (θ ^ p)) (wittReductionSpec p k) ∧
      ¬ ∃ L : (product θ (θ ^ p)).Modules,
        SheafOfModules.IsInvertible (product θ (θ ^ p)).sheaf.obj
          (product θ (θ ^ p)).ringCatSheaf.property L ∧
        Nonempty ((Scheme.Modules.pullback (productSpecialization p k θ (θ ^ p) hθ')).obj L ≅
          legendreFrobeniusGraphLineBundle p k (red θ)) := by
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  obtain ⟨param, h₀, h₁, hH⟩ := OddLegendre.exists_coeff_cubic_pow_eq_zero
    (k := k) p Fact.out hp₂
  obtain ⟨θ, hθ⟩ := OddLegendre.wittReduction_surjective p k param
  subst param
  have hpow : red (θ ^ p) = frobenius k p (red θ) := map_pow red θ p
  have h₀' : red (θ ^ p) ≠ 0 := by
    rw [hpow]
    exact pow_ne_zero p h₀
  have h₁' : red (θ ^ p) ≠ 1 := fun h =>
    h₁ ((frobenius k p).injective ((hpow.symm.trans h).trans (map_one _).symm))
  obtain ⟨hproper, hsmooth⟩ :=
    isProper_smooth_product_witt p k hp₂ θ (θ ^ p) h₀ h₁ h₀' h₁'
  refine ⟨θ, hpow, isElliptic_family_field p k hp₂ _ h₀ h₁,
    isInvertible_legendreFrobeniusGraphLineBundle p k hp₂ _ h₀ h₁, hproper, hsmooth,
    isPullback_productSpecialization p k θ (θ ^ p) hpow, ?_⟩
  rintro ⟨L, hL, ⟨e⟩⟩
  exact @legendreFrobeniusGraphLineBundle_nonlift p _ k _ _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ hH L hL e

#print axioms legendreFrobeniusGraphLineBundle_nonlift
#print axioms exists_nonliftable_graph_lineBundle

end HartshorneC.OddGraph
