module
public import HartshorneC.OddProjectionAssemble
public import HartshorneC.IncidenceOddProjectionSupply

/-! Embedded non-liftability over the prime field at the first Witt step. -/
public section
open CategoryTheory AlgebraicGeometry
namespace HartshorneC
open OddSplit

/-- For every odd prime, some smooth integral space curve over the prime field
admits no flat embedded lift over the integers modulo the square of that prime. -/
theorem odd_prime_square (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsIntegral C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
        ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  letI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have h₂ : IsUnit (2 : K) :=
    isUnit_iff_ne_zero.mpr (Ring.two_ne_zero (R := K) (by rwa [ringChar.eq K p]))
  exact odd_prime_curve_of_supply p hp₂ (projectionSupply_of_pencilSupply h₂ (pencil_supply K))

#print axioms odd_prime_square
end HartshorneC
