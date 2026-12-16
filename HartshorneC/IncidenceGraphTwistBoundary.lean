module

public import HartshorneC.OddGraphFibreLegendre

/-! The boundary divisor given by the zero section of the second Legendre factor. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph
open AlgebraicGeometry.ModuliEllipticCurves
open Stacks.Divisors (divisorSheaf IsEffectiveCartierDivisor)

namespace HartshorneC.IncidenceGraphTwist

universe u

set_option backward.isDefEq.respectTransparency false

/-- The first projection of the product pointed along the zero section of the second factor. -/
def boundaryFamily {R : Type u} [CommRing R] (param param' : R) :
    PointedFamily (family param).total :=
  graphFamily (x := (family param).map) (y := (family param').map)
    ((family param).map ≫ (family param').zero) (by rw [Category.assoc, (family param').zero_map,
      Category.comp_id])

/-- The effective boundary divisor given by the first factor times the zero section. -/
abbrev boundary {R : Type u} [CommRing R] (param param' : R) :
    (product param param').IdealSheafData :=
  (boundaryFamily param param').zeroDivisor

/-- The boundary line bundle on the product. -/
abbrev boundaryLine {R : Type u} [CommRing R] (param param' : R) :
    (product param param').Modules := divisorSheaf (boundary param param')

theorem isEffectiveCartierDivisor_boundary {R : Type u} [CommRing R] (param param' : R)
    [IsSeparated (family param').map] [SmoothOfRelativeDimension 1 (family param').map] :
    IsEffectiveCartierDivisor (boundary param param') := by
  let E := boundaryFamily param param'
  have hsq : IsPullback (pullback.snd (family param).map (family param').map) E.map
      (family param').map (family param).map := (IsPullback.of_hasPullback _ _).flip
  have : IsSeparated E.map := MorphismProperty.of_isPullback hsq inferInstance
  have : SmoothOfRelativeDimension 1 E.map :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback hsq inferInstance
  exact PointedFamily.isEffectiveCartierDivisor_zeroDivisor E

theorem isInvertible_boundaryLine {R : Type u} [CommRing R] (param param' : R)
    [IsSeparated (family param').map] [SmoothOfRelativeDimension 1 (family param').map] :
    SheafOfModules.IsInvertible _ _ (boundaryLine param param') := by
  have : IsEffectiveCartierDivisor (boundary param param') := isEffectiveCartierDivisor_boundary _ _
  exact Stacks.Divisors.isInvertible_divisorSheaf (boundary param param')

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- The boundary section specializes to the same section on the special product. -/
@[reassoc]
theorem boundary_zero_comp_productSpecialization (θ θ' : W₂) {param' : k}
    (hθ' : red θ' = param') :
    (boundaryFamily (red θ) param').zero ≫ productSpecialization p k θ θ' hθ' =
      mapFamily red θ ≫ (boundaryFamily θ θ').zero := by
  subst param'
  apply pullback.hom_ext
  · simp [boundaryFamily, graphFamily, Category.assoc]
  · simp only [boundaryFamily, graphFamily, Category.assoc, productSpecialization_snd,
      HartshorneC.OddLegendre.FormalChart.familyMapTo, eqToHom_refl, Category.id_comp,
      graph_snd_assoc, graph_snd]
    rw [zero_mapFamily, ← (isPullback_specialization p k θ).w_assoc]

/-- The divisor of the boundary on the fixed Witt product specializes scheme-theoretically. -/
theorem boundary_comap_productSpecialization (θ θ' : W₂) {param' : k}
    (hθ' : red θ' = param') [IsSeparated (family θ').map] :
    (boundary θ θ').comap (productSpecialization p k θ θ' hθ') = boundary (red θ) param' := by
  let E := boundaryFamily θ θ'
  let E₀ := boundaryFamily (red θ) param'
  let hsq := isPullback_fst_productSpecialization p k θ θ' hθ'
  have : IsSeparated E.map := by
    change IsSeparated (pullback.fst (family θ).map (family θ').map)
    infer_instance
  have heq : (cartesianPointedFamily E hsq).zero = E₀.zero := by
    apply hsq.hom_ext
    · rw [cartesianPointedFamily_zero_comp]
      exact (boundary_zero_comp_productSpecialization p k θ θ' hθ').symm
    · exact (cartesianPointedFamily E hsq).zero_map.trans E₀.zero_map.symm
  refine (zeroDivisor_cartesianPointedFamily E hsq).symm.trans ?_
  change (cartesianPointedFamily E hsq).zeroDivisor = E₀.zeroDivisor
  simp only [PointedFamily.zeroDivisor_eq_ker, heq]

/-- The line bundle of the boundary on the special surface has the boundary line bundle on
the Witt surface as a lift. -/
def boundaryLinePullbackIso (θ θ' : W₂) {param' : k} (hθ' : red θ' = param')
    [IsSeparated (family θ').map] [SmoothOfRelativeDimension 1 (family θ').map] :
    (Scheme.Modules.pullback (productSpecialization p k θ θ' hθ')).obj (boundaryLine θ θ') ≅
      boundaryLine (red θ) param' := by
  let E := boundaryFamily θ θ'
  let r := productSpecialization p k θ θ' hθ'
  let hsq := isPullback_fst_productSpecialization p k θ θ' hθ'
  have : IsSeparated E.map := by
    change IsSeparated (pullback.fst (family θ).map (family θ').map)
    infer_instance
  have : SmoothOfRelativeDimension 1 E.map :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (show IsPullback (pullback.snd (family θ).map (family θ').map) E.map
        (family θ').map (family θ).map from (IsPullback.of_hasPullback _ _).flip) inferInstance
  have : IsEffectiveCartierDivisor (boundary θ θ') := isEffectiveCartierDivisor_boundary _ _
  have : Stacks.Divisors.IsPullbackDefined r (boundary θ θ') :=
    isEffectiveCartierDivisor_zeroDivisor_comap E hsq
  exact Stacks.Divisors.invertibleSheafPullbackIso r (boundary θ θ') ≪≫
    eqToIso (congrArg divisorSheaf (boundary_comap_productSpecialization p k θ θ' hθ'))

#print axioms boundary_comap_productSpecialization
#print axioms boundaryLinePullbackIso

end HartshorneC.IncidenceGraphTwist
