module

public import HartshorneC.FullPrimeCurveExistence

/-! The prime-field theorem and its direct consequence for Conjecture C. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC

/-- Every field of characteristic p has a counterexample, obtained by scalar
extension of the single prime-field witness in that characteristic. -/
theorem primeFieldConjectureC : PrimeFieldConjectureC := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  exact Full.hasBadCurve_of_charP p (ZMod p)

/-- In particular, Conjecture C follows from the prime-field theorem. -/
theorem conjectureC_from_prime_field : ConjectureC :=
  primeFieldConjectureC.implies_conjectureC

/-- The full arbitrary-ramification formulation, derived here from a
prime-field witness by extending to its algebraic closure. -/
theorem geometric_from_prime_field (p : ℕ) (hp : p.Prime) :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ IsAlgClosed k ∧
      ∃ (C : Scheme) (i : C ⟶ P3 (.of k)),
        Nonempty C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of k)) ∧
        GeometricallyIntegral (i ≫ structureMap (.of k)) ∧
        NoCharZeroLift i ∧ PrimeLocalConclusion i :=
  primeFieldConjectureC.implies_solution p hp

#print axioms primeFieldConjectureC
#print axioms conjectureC_from_prime_field
#print axioms geometric_from_prime_field

end HartshorneC
