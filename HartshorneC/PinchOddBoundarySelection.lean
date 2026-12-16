module

public import HartshorneC.PinchOddBoundaryProjection
public import HartshorneC.IncidenceOddProjectionSelection

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Hom TopologicalSpace
open Stacks.Ample Stacks.Bertini Stacks.ProjectiveFromSections Opposite

namespace HartshorneC.OddSplit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The boundary part of projection selection gives unramifiedness at
the closed points of the zero scheme of the first section where the
second section does not vanish. -/
theorem unramifiedAt_projectionOfSections_of_boundary_selection
    (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k] [FiniteDimensional D.k D.V]
    [LocallyOfFiniteType D.toBase] (s₀ s₁ : Γ(D.L, ⊤)) (v w : D.V) :
    let s : Fin 4 → Γ(D.L, ⊤) := Fin.cons s₀ ![s₁, D.sectionOf v, D.sectionOf w]
    let U := nvCover s (1 : Fin 4)
    let J := (AlgebraicGeometry.zeroScheme D.X D.L (s 0)).comap U.ι
    let j := J.subschemeι
    let q := U.ι ≫ D.toBase
    let θ := (ratioSectionsLinear D.toBase (s 1) U le_rfl).comp D.ψ
    let θY : D.V →ₗ[D.k] globalSections D.k ((j ≫ q) ≫ 𝟙 _) J.subscheme.unitModule :=
      Category.comp_id (j ≫ q) ▸ (appTopFunctionsLinear j q).comp θ
    ∀ [SmoothOfRelativeDimension 1 (j ≫ q)],
      let F := relativeDerivativeFamily (j ≫ q) (𝟙 _) θY
      ∀ hs : GeneratesStalks s,
      ∀ [LocallyOfFiniteType (projectionOfSections D.toBase s hs)],
      (∀ y : J.subscheme, y ∈ nonvanishingLocus F.L (F.sectionOf v) ∨
        y ∈ nonvanishingLocus F.L (F.sectionOf w)) →
      ∀ x : D.X, IsClosed ({x} : Set D.X) →
        x ∉ nonvanishingLocus D.L s₀ → x ∈ nonvanishingLocus D.L s₁ →
        UnramifiedAt (projectionOfSections D.toBase s hs) x := by
  intro s U J j q θ θY hq F hs hfinite hboundary x hx h₀ h₁
  let z : U.toScheme := ⟨x, h₁⟩
  have hz : z ∈ J.support := by
    change z ∈ ((AlgebraicGeometry.zeroScheme D.X D.L s₀).comap U.ι).support
    rw [Scheme.IdealSheafData.support_comap]
    exact of_not_not fun h => h₀
      ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme D.L s₀ x).mpr h)
  obtain ⟨y, hyz⟩ := (show z ∈ Set.range j by rwa [J.range_subschemeι])
  have hyx : U.ι (j y) = x := congrArg U.ι hyz
  have hy : IsClosed ({y} : Set J.subscheme) := by
    have hpre : (U.ι ∘ j) ⁻¹' ({x} : Set D.X) = {y} := by
      ext y'
      change U.ι (j y') = x ↔ y' = y
      rw [← hyx]
      exact ⟨fun h => j.injective (U.ι.injective h), congrArg (U.ι ∘ j)⟩
    rw [← hpre]
    exact hx.preimage (U.ι.continuous.comp j.continuous)
  rw [← hyx]
  have : SmoothOfRelativeDimension 1
      (((AlgebraicGeometry.zeroScheme D.X D.L (s 0)).comap (nvCover s 1).ι).subschemeι ≫
        (nvCover s 1).ι ≫ D.toBase) := hq
  have hd (u : D.V) :
      y ∈ nonvanishingLocus F.L (F.sectionOf u) →
      y ∈ nonvanishingLocus (relativeDifferentials (j ≫ q))
        ((universalRelativeDerivation (j ≫ q)).d (X := op ⊤) (j.appTop (θ u))) := by
    intro hu
    change y ∈ nonvanishingLocus (relativeDifferentials (j ≫ q))
      ((universalRelativeDerivation (j ≫ q)).d (X := op ⊤) (j.appTop (θ u))) at hu
    exact hu
  rcases hboundary y with hv | hw
  · refine unramifiedAt_projectionOfSections_of_boundary_derivative D.toBase s hs
      1 0 2 (by decide) (by decide) (by decide) y hy (hyx.symm ▸ hx) ?_
    exact hd v hv
  · refine unramifiedAt_projectionOfSections_of_boundary_derivative D.toBase s hs
      1 0 3 (by decide) (by decide) (by decide) y hy (hyx.symm ▸ hx) ?_
    exact hd w hw

#print axioms unramifiedAt_projectionOfSections_of_boundary_selection

end HartshorneC.OddSplit
