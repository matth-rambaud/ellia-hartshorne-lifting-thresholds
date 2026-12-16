module

public import HartshorneC.PinchOddBoundarySelection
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
theorem boundary_explicit
    (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k] [FiniteDimensional D.k D.V]
    [LocallyOfFiniteType D.toBase] (s₀ s₁ : Γ(D.L, ⊤)) (v w : D.V) :
    let s : Fin 4 → Γ(D.L, ⊤) := Fin.cons s₀ ![s₁, D.sectionOf v, D.sectionOf w]
    ∀ a b : Γ(D.L,⊤), a = s 0 → b = s 1 →
    let U := nvOpen D.L b
    let J := (AlgebraicGeometry.zeroScheme D.X D.L a).comap U.ι
    let j := J.subschemeι
    let q := U.ι ≫ D.toBase
    let θ := (ratioSectionsLinear D.toBase b U le_rfl).comp D.ψ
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
  intro s a b ha hb
  subst a b
  exact unramifiedAt_projectionOfSections_of_boundary_selection D s₀ s₁ v w

#print axioms boundary_explicit
end HartshorneC.OddSplit
