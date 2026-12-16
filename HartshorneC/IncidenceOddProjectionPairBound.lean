module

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

/-- An isomorphism carrying the four generating sections to their
counterparts preserves the projective morphism. -/
theorem projectionOfSections_congr {R : CommRingCat} {X : Scheme} (f : X ⟶ Spec R)
    {L M : X.Modules} [IsInvertibleModule X L] [IsInvertibleModule X M]
    (e : L ≅ M) (s : Fin 4 → Γ(L, ⊤)) (t : Fin 4 → Γ(M, ⊤))
    (hs : GeneratesStalks s) (ht : GeneratesStalks t) (he : ∀ i, e.hom.app ⊤ (s i) = t i) :
    projectionOfSections f s hs = projectionOfSections f t ht := by
  obtain ⟨b, hb⟩ := exists_iso_pullback_toProjectiveSpaceOver s hs f
  have heq : toProjectiveSpaceOver s hs f = toProjectiveSpaceOver t ht f := by
    refine (eq_toProjectiveSpaceOver_iff t ht f _).mpr ⟨toProjectiveSpaceOver_fst s hs f, b ≪≫ e, ?_⟩
    intro i
    rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hb, he]
  exact congrArg (fun g => g ≫ (projectionSpaceIso R).inv) heq

namespace OddSplit

open HartshorneC.IncidenceLegendre HartshorneC.OddGraph

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- The special Legendre product admits a finite projection whose locus
of distinct pairs has dimension at most one, and that projection lifts
to a morphism on the Witt product. -/
theorem exists_witt_projection_pair_bound (θ θ' : W₂) {a' : k}
    (hθ' : red θ' = a')
    [IrreducibleSpace (product (red θ) a')]
    (hdim : topologicalKrullDim (product (red θ) a') = 2)
    (x : product (red θ) a') (hx : IsClosed ({x} : Set (product (red θ) a')))
    (h₂ : (IsLocalRing.maximalIdeal ((product (red θ) a').presheaf.stalk x)).spanFinrank = 2)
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
      topologicalKrullDim (projectionPairOpen F₀).toScheme ≤ 1 := by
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
  obtain ⟨d, hd, s, hs, hfin, hunr, hsingle⟩ :=
    exists_high_power_projection_unramified_singleton_fibre f₀ hdim.le x hx h₂ H₀ hamp₀ (N + 1)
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
      (structureMap (.of k)) x hx hunr hsingle⟩

/-- The dimension and cotangent hypotheses hold on the Legendre surface
and its Frobenius twist used in the Witt obstruction. -/
theorem exists_witt_frobenius_projection_pair_bound (hp₂ : p ≠ 2) (θ : W₂)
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
      topologicalKrullDim (projectionPairOpen F₀).toScheme ≤ 1 := by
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
  obtain ⟨x, _, hx⟩ := Stacks.SerreAffinenessCriterion.exists_isClosed_singleton_mem
    (isClosed_univ : IsClosed (Set.univ : Set X)) Set.univ_nonempty
  have hdim := smooth_dimension 2 f
  let R := X.presheaf.stalk x
  let : IsRegularLocalRing R := isRegularLocalRing_stalk_of_smooth_over_field f x
  have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  have hlocal := smooth_local_dimension 2 f x
  rw [topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f x hx] at hlocal
  have h₂ : (IsLocalRing.maximalIdeal R).spanFinrank = 2 := by
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact_mod_cast hreg.trans hlocal
  exact exists_witt_projection_pair_bound p k θ (θ ^ p) hθ' hdim x hx h₂ H hH

#print axioms exists_witt_frobenius_projection_pair_bound
#print axioms exists_witt_projection_pair_bound

end OddSplit

end HartshorneC
