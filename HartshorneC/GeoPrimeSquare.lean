module
public import HartshorneC.GeoSurface

/-! The first obstructed embedded lifting step in odd characteristic. -/
public section
open CategoryTheory AlgebraicGeometry Stacks.ProjectiveCohomology
namespace HartshorneC

/-- For every odd prime, some smooth geometrically integral space curve over
the prime field has no flat embedded lift modulo the square of the prime. -/
theorem odd_prime_square_geometrically_integral (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ red : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) := by
  let : Fact p.Prime := ⟨hp⟩
  apply Geo.odd_geometric_square_of_surfaces p hp hp₂
  intro Y i hn _ hc hs
  have : SmoothOfRelativeDimension 1
      ((i ≫ (projectiveModelIso (.of (ZMod p))).hom) ≫ projModelToSpec (ZMod p) 3) := by
    rw [Category.assoc, projectiveModelIso_hom_structure]
    exact hs
  exact Geo.containing_surfaces p _

#print axioms odd_prime_square_geometrically_integral
end HartshorneC
