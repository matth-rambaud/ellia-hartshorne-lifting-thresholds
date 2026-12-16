module

public import HartshorneC.IncidenceOddProjectionHighPower
public import HartshorneC.DivisorOddDerivativeRankSmooth
public import HartshorneC.OddProjectionSupply

/-! The projection supply for all sufficiently high ample powers. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.InvertibleStalk Stacks.Bertini

namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Smooth transverse pencils and their projection construction give
projections in arbitrarily high powers of any ample line bundle. -/
theorem projectionSupply_of_pencilSupply
    {k : Type} [Field k] [IsAlgClosed k]
    (h₂ : IsUnit (2 : k)) (hpencil : PencilSupply k) : ProjectionSupply k := by
  intro X _ f _ _ H _ hH N
  let : LocallyOfFiniteType f := IsProper.toLocallyOfFiniteType
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : IsNoetherian X := ⟨⟩
  obtain ⟨M, hM⟩ := exists_eventually_projection_pencil_with_jets f H hH
  let d := max N M
  obtain ⟨hL, hgen, s₀, s₁, x₀, hx₀, h₀, h₁, hC, hD, hcut, hjet₀, hjets⟩ :=
    hM d (le_max_right _ _)
  let L := tensorPowModule X H (d : ℤ)
  let : SmoothOfRelativeDimension 1 ((zeroScheme X L s₀).subschemeι ≫ f) := hC
  let : SmoothOfRelativeDimension 1 ((zeroScheme X L s₁).subschemeι ≫ f) := hD
  have hf := sectionCotangentCoordinates_ne_zero_of_smooth_zeroScheme f s₁ s₀ x₀ hx₀ h₀ h₁ hD
  exact ⟨d, le_max_left _ _,
    hpencil f hL s₀ s₁ x₀ hx₀ h₀ h₁ hgen hcut hjet₀ hf hjets h₂⟩

#print axioms projectionSupply_of_pencilSupply

end HartshorneC.OddSplit
