module
public import HartshorneC.IncidenceOddProjectionPairBound
public import HartshorneC.PinchOddDescentSimpleProjection
public import HartshorneC.OddProjectionSimple

public import HartshorneC.IncidenceOddProjectionLocal
public import HartshorneC.IncidenceGraphChartIntegral
public import HartshorneC.SmoothDimension
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

/-! A Witt-liftable finite projection with one-dimensional distinct-pair
locus on the special fibre. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule pullbackTensorPowModuleIntIso)

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace OddSplit

open HartshorneC.IncidenceLegendre HartshorneC.OddGraph

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

def ProjectionSupply (k : Type) [Field k] : Prop :=
  ∀ {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 2 f]
    (H : X.Modules) [IsInvertibleModule X H] (_ : Scheme.Modules.IsAmple X H) (N : ℕ),
    ∃ d : ℕ, N ≤ d ∧
      let L := tensorPowModule X H (d : ℤ)
      ∃ (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s) (x : X),
        let F := projectionOfSections f s hs
        IsClosed ({x} : Set X) ∧ IsFinite F ∧ UnramifiedAt F x ∧
          F.base ⁻¹' {F x} = {x} ∧ SimpleRamification F

/-- The special Legendre product admits a finite projection whose locus
of distinct pairs has dimension at most one, and that projection lifts
to a morphism on the Witt product. -/
theorem witt_simple_projection (hproj : ProjectionSupply k) (θ θ' : W₂) {a' : k}
    (hθ' : red θ' = a')
    [IsIntegral (product (red θ) a')] [SmoothOfRelativeDimension 2 (productProjection (red θ) a')]
    (hdim : topologicalKrullDim (product (red θ) a') = 2)
    (H : (product θ θ').Modules)
    [IsInvertibleModule (product θ θ') H]
    (hH : Scheme.Modules.IsAmple (product θ θ') H) :
    ∃ (F : product θ θ' ⟶ P3 (.of W₂))
      (F₀ : product (red θ) a' ⟶ P3 (.of k)) (hfin : IsFinite F₀),
      letI : IsFinite F₀ := hfin
      F ≫ structureMap (.of W₂) = productProjection θ θ' ∧
      F₀ ≫ structureMap (.of k) = productProjection (red θ) a' ∧
      productSpecialization p k θ θ' hθ' ≫ F =
        F₀ ≫ ambientMap (CommRingCat.ofHom red) ∧
      topologicalKrullDim (projectionPairOpen F₀).toScheme ≤ 1 ∧ SimpleRamification F₀ := by
  let X := product θ θ'
  let Y := product (red θ) a'
  let f₀ := productProjection (red θ) a'
  let r := productSpecialization p k θ θ' hθ'
  let hp : IsProper f₀ := (isProjective_productProjection (red θ) a').isProper
  let : LocallyOfFiniteType f₀ := hp.toLocallyOfFiniteType
  let : QuasiCompact f₀ := @instQuasiCompactOfUniversallyClosed _ _ f₀ hp.toUniversallyClosed
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f₀
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f₀
  let : IsNoetherian Y := ⟨⟩
  let : IsClosedImmersion r := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_productSpecialization p k θ θ' hθ').flip (isClosedImmersion_wittReductionSpec p k)
  let H₀ := (Scheme.Modules.pullback r).obj H
  let : IsInvertibleModule Y H₀ := Stacks.InvertiblePullback.isInvertibleModule_pullback r H
  have hamp₀ : Scheme.Modules.IsAmple Y H₀ :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion r H hH
  obtain ⟨N, hN⟩ :=
    exists_eventually_witt_projection_lift p k θ θ' hθ' H H hH 1 Nat.one_pos
  obtain ⟨d, hd, s, hs, x, hx, hfin, hunr, hsingle, hsimple⟩ :=
    hproj f₀ H₀ hamp₀ (N + 1)
  let n := d - 1
  have hn : N ≤ n := by omega
  let L := twistModule X H H ((1 * n : ℕ) : ℤ)
  let : IsInvertibleModule X L := IncidenceGraphTwist.isInvertible_twistModule H H _
  let M := (Scheme.Modules.pullback r).obj L
  let : IsInvertibleModule Y M := Stacks.InvertiblePullback.isInvertibleModule_pullback r L
  let e' : L ≅ tensorPowModule X H (d : ℤ) :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso X
      (tensorPowModuleOneIso X H).symm (Iso.refl _) ≪≫
      tensorPowModuleAddIso X H 1 _ ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X H (by
        simp only [one_mul]
        omega)
  let e : M ≅ tensorPowModule Y H₀ (d : ℤ) :=
    (Scheme.Modules.pullback r).mapIso e' ≪≫ pullbackTensorPowModuleIntIso r H d
  let t (j : Fin 4) := e.inv.app ⊤ (s j)
  have ht : GeneratesStalks t := by
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem t fun y => ?_
    obtain ⟨j, hj⟩ := exists_mem_nvCover_of_generatesStalks s hs y
    refine ⟨j, ?_⟩
    change y ∈ nonvanishingLocus M (e.symm.hom.app ⊤ (s j))
    rw [nonvanishingLocus_congr e.symm (s j)]
    exact hj
  have hte : ∀ j, e.hom.app ⊤ (t j) = s j := fun j => by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]
    rfl
  have hproj := projectionOfSections_congr f₀ e t s ht hs hte
  obtain ⟨F, hF, hrF⟩ := hN n hn t ht
  rw [hproj] at hrF
  let F₀ := projectionOfSections f₀ s hs
  have hq : LocallyOfFiniteType (structureMap (.of k)) := by
    rw [← projectiveModelIso_hom_structure,
      ← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    let := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff (CommRingCat.of k) 3
    infer_instance
  let : IsFinite F₀ := hfin
  exact ⟨F, F₀, hfin, hF, projectionOfSections_structure f₀ s hs, hrF,
    topologicalKrullDim_projectionPairOpen_le_one_of_singleton hdim F₀
      (structureMap (.of k)) x hx hunr hsingle, hsimple⟩

/-- The dimension and cotangent hypotheses hold on the Legendre surface
and its Frobenius twist used in the Witt obstruction. -/
theorem frobenius_simple_projection (hproj : ProjectionSupply k) (hp₂ : p ≠ 2) (θ : W₂)
    (hθ' : red (θ ^ p) = frobenius k p (red θ))
    (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
    (H : (product θ (θ ^ p)).Modules)
    [IsInvertibleModule (product θ (θ ^ p)) H]
    (hH : Scheme.Modules.IsAmple (product θ (θ ^ p)) H) :
    let a' := frobenius k p (red θ)
    ∃ (F : product θ (θ ^ p) ⟶ P3 (.of W₂))
      (F₀ : product (red θ) a' ⟶ P3 (.of k)) (hfin : IsFinite F₀),
      letI : IsFinite F₀ := hfin
      F ≫ structureMap (.of W₂) = productProjection θ (θ ^ p) ∧
      F₀ ≫ structureMap (.of k) = productProjection (red θ) a' ∧
      productSpecialization p k θ (θ ^ p) hθ' ≫ F =
        F₀ ≫ ambientMap (CommRingCat.ofHom red) ∧
      topologicalKrullDim (projectionPairOpen F₀).toScheme ≤ 1 ∧ SimpleRamification F₀ := by
  intro a'
  let X := product (red θ) a'
  let f := productProjection (red θ) a'
  let : IsIntegral X := IncidenceGraphChart.isIntegral_frobeniusProduct p k hp₂ (red θ) h₀ h₁
  let : SmoothOfRelativeDimension 2 f := smoothOfRelativeDimension_productProjection
    (isElliptic_family_field p k hp₂ (red θ) h₀ h₁)
    (isElliptic_family_frobenius p k hp₂ (red θ) h₀ h₁)
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  let hp : IsProper f := (isProjective_productProjection (red θ) a').isProper
  let : LocallyOfFiniteType f := hp.toLocallyOfFiniteType
  let : QuasiCompact f := @instQuasiCompactOfUniversallyClosed _ _ f hp.toUniversallyClosed
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hdim := smooth_dimension 2 f
  exact witt_simple_projection p k hproj θ (θ ^ p) hθ' hdim H hH

theorem odd_prime_curve_of_supply (hp₂ : p ≠ 2)
    (hs : ProjectionSupply (AlgebraicClosure (ZMod p))) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
        Nonempty C ∧ IsIntegral C ∧ IsClosedImmersion i ∧
          SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
          ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨θ,hpow,h₀,h₁,h⟩ := exists_primeField_integralCurve_of_simple_projection p hp₂
  obtain ⟨H,hH,_,ha,_⟩ := exists_ample_productSpecialization p K θ (θ ^ p) hpow
  obtain ⟨F,F₀,hfin,_,hf,hr,hd,hsim⟩ :=
    frobenius_simple_projection p K hs hp₂ θ hpow h₀ h₁ H ha
  exact h F F₀ hf hr hd hsim

#print axioms odd_prime_curve_of_supply
end OddSplit
end HartshorneC
