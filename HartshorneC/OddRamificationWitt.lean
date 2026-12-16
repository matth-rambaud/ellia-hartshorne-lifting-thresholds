module
public import HartshorneC.OddRamificationCut
public import HartshorneC.DivisorOddBertiniEquation
public import HartshorneC.OddSmoothWittCurve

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
open CategoryTheory.Abelian CategoryTheory.Limits Stacks.Ample TopologicalSpace

private theorem proper_aux {X Y : Scheme} (q : X ⟶ Y) [IsProper q] : LocallyOfFiniteType q ∧ QuasiCompact q := ⟨inferInstance,inferInstance⟩

/-- Sufficient local and pair conditions on one liftable projection from
the obstructed product. -/
theorem exists_witt_curve_of_simple_projection (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hpow : red (θ ^ p) = frobenius k p (red θ))
      (_ : red θ ≠ 0) (_ : red θ ≠ 1),
    ∀ (F : (X₂ θ) ⟶ P3 (.of W₂)) (F₀ : (X₀ θ) ⟶ P3 (.of k)) [IsFinite F₀],
      F₀ ≫ structureMap (.of k) = (f₀ θ) →
      r[θ,hpow] ≫ F = F₀ ≫ ambientMap (CommRingCat.ofHom red) →
      topologicalKrullDim (projectionPairOpen F₀).toScheme ≤ 1 →
      SimpleRamification F₀ →
      ∃ (C : Scheme) (i : C ⟶ P3 (.of k)), IsIntegral C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of k)) ∧
        ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) := by
  obtain ⟨θ,hpow,h₀,h₁,hproper,hsmooth,hpb,htw⟩ :=
    exists_witt_product_obstructed_projections p k hp₂
  refine ⟨θ,hpow,h₀,h₁,?_⟩
  intro F F₀ hfinite hf hF hd hr
  have : IsIntegral (X₀ θ) :=
    IncidenceGraphChart.isIntegral_frobeniusProduct p k hp₂ (red θ) h₀ h₁
  let : IsProper (f₀ θ) := (isProjective_productProjection (red θ) _).isProper
  have : SmoothOfRelativeDimension 2 (f₀ θ) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 2)).of_isPullback hpb hsmooth
  let : Smooth (f₀ θ) := SmoothOfRelativeDimension.smooth 2 _
  obtain ⟨hlft,hqc⟩ := proper_aux (f₀ θ)
  have : IsLocallyNoetherian (X₀ θ) := LocallyOfFiniteType.isLocallyNoetherian (f₀ θ)
  have : CompactSpace (X₀ θ) := QuasiCompact.compactSpace_of_compactSpace (f₀ θ)
  have := Scheme.Modules.hasDerivedCategory (X₀ θ)
  have : HasExt.{0} (X₀ θ).Modules := hasExt_of_hasDerivedCategory _
  obtain ⟨H,hH,hH₀,-,ha⟩ := exists_ample_productSpecialization p k θ (θ ^ p) hpow
  let A := frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁
  let H₀ := (Scheme.Modules.pullback (r[θ,hpow])).obj H
  have : IsInvertibleModule (X₀ θ) A := isInvertible_frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁
  have : IsInvertibleModule (X₀ θ) H₀ := hH₀
  let g := structureMap (.of k)
  have : LocallyOfFiniteType g := by
    unfold g
    rw [← projectiveModelIso_hom_structure,
      ← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    let := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff (CommRingCat.of k) 3
    infer_instance
  let M := cokernel (projectionDifferential F₀ g)
  have : LocallyOfFiniteType (F₀ ≫ g) := by rw [show F₀ ≫ g = _ from hf]; infer_instance
  have : M.IsCoherent := (differential_kernel_cokernel_isCoherent F₀ (F₀ ≫ g) g (by simp)).2
  let I := annihilatorIdeal M
  obtain ⟨hred,hfin,hcl⟩ := simpleSupport_reduced M (simpleSupport_of_ramification F₀ g hr)
  have hj : HorizontalSections (f₀ θ) I := by
    intro L hL nabla
    have : IsInvertibleModule (X₀ θ) L := @isInvertibleModule_of_isInvertible _ L hL
    exact exists_prescribed_cartierEquationDifferential_zero (f₀ θ) I hfin hcl L nabla
  obtain ⟨N,hN⟩ := exists_split_embedded_member (f₀ θ) F₀ hf hd I le_rfl hfin hcl hj
    A H₀ ha p (Fact.out : p.Prime).pos
  obtain ⟨_,⟨nabla⟩,hno⟩ := htw H hH N
  obtain ⟨D,hD,⟨e⟩,hi,hs,hc,σ,hσ⟩ := hN N le_rfl nabla
  refine ⟨D.subscheme, D.subschemeι ≫ F₀, hi,hc,?_,hno D hD e F F₀ hF _ rfl σ hσ⟩
  rwa [Category.assoc,hf]

#print axioms exists_witt_curve_of_simple_projection
end HartshorneC.OddSplit
