module
public import HartshorneC.GeoCombine

/-! Reduction of the odd-prime geometric statement to smooth containing surfaces. -/
public section
open CategoryTheory AlgebraicGeometry
namespace HartshorneC.Geo

theorem odd_geometric_square_of_surfaces (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : ∀ (Y : Scheme) (i : Y ⟶ P3 (.of (ZMod p))), Nonempty Y → IsIntegral Y →
      IsClosedImmersion i → SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) →
      HasContainingSurfaces (i ≫ (projectiveModelIso (.of (ZMod p))).hom)) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ red : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨Y,i,hn,hi,hc,hs,hno⟩ := odd_prime_square p hp hp₂
  obtain ⟨C,j,hC,hj,hsm,hg,htransfer⟩ := combine i (h Y i hn hi hc hs)
  exact ⟨C,j,hC,hj,hsm,hg,fun red hl => hno red (htransfer 2 (by decide) red hl)⟩

#print axioms odd_geometric_square_of_surfaces
end HartshorneC.Geo
