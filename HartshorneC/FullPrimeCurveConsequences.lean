module

public import HartshorneC.PrimeThreshold
public import HartshorneC.PrimeCorollary

/-! Consequences of the prime-field finite-order counterexample. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC.Full

/-- A prime-field counterexample obstructing lifts at length `2e+1`
in particular obstructs lifts modulo `p^3`. -/
theorem exists_no_zmod_cube_of_prime_counterexample (p : ℕ) [Fact p.Prime]
    (h : ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      NoTwiceOrderLift p i ∧ NoCharZeroLift i) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ red : ZMod (p ^ 3) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) := by
  obtain ⟨C, i, hC, hi, hs, hg, hno, _⟩ := h
  exact ⟨C, i, hC, hi, hs, hg, hno.no_zmod_cube⟩

/-- A prime-field counterexample gives a counterexample over every field
of the same characteristic. -/
theorem hasBadCurve_of_prime_counterexample (p : ℕ) [Fact p.Prime]
    (h : ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      NoTwiceOrderLift p i ∧ NoCharZeroLift i)
    (K : Type) [Field K] [CharP K p] : HasBadCurve K := by
  obtain ⟨C, i, hC, hi, hs, hg, _, hno⟩ := h
  have hbad : HasBadCurve (ZMod p) := ⟨C, i, hC, hi, hs, hg, hno⟩
  exact hbad.of_primeField K

#print axioms exists_no_zmod_cube_of_prime_counterexample
#print axioms hasBadCurve_of_prime_counterexample

end HartshorneC.Full
