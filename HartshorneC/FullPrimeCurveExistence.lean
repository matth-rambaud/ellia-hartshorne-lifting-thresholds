module

public import HartshorneC.FullPrimeCurveSection
public import HartshorneC.FullPrimeCurveConsequences
public import HartshorneC.IncidencePrimeFinalSection

/-! The smooth prime-field counterexample with a finite-order lift obstruction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC.Full

/-- For every prime `p`, there is a smooth geometrically integral curve in
projective three-space over `ZMod p` with the finite-order lift obstruction
`NoTwiceOrderLift` and hence no flat embedded characteristic-zero lift. -/
theorem exists_prime_counterexample (p : ℕ) [Fact p.Prime] :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      NoTwiceOrderLift p i ∧ NoCharZeroLift i := by
  apply exists_prime_counterexample_of_smooth_section p
  intro d q hd hq hne hsm hgeom M hM b
  exact PrimeCurveTwist.exists_high_smooth_section p q hd hq M b

/-- For each prime `p`, a smooth geometrically integral prime-field
space curve fails to lift over `ZMod (p^3)`. -/
theorem exists_no_zmod_cube (p : ℕ) [Fact p.Prime] :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ red : ZMod (p ^ 3) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) :=
  exists_no_zmod_cube_of_prime_counterexample p (exists_prime_counterexample p)

/-- A smooth geometrically integral space curve over `ZMod 2` fails to
lift over `ZMod 8`. -/
theorem exists_no_zmod_eight :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod 2))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod 2))) ∧
      ∀ red : ZMod 8 →+* ZMod 2, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_no_zmod_cube 2

/-- Every field of characteristic `p` admits a smooth geometrically
integral space curve with no flat embedded characteristic-zero lift. -/
theorem hasBadCurve_of_charP (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    HasBadCurve K :=
  hasBadCurve_of_prime_counterexample p (exists_prime_counterexample p) K

#print axioms exists_prime_counterexample
#print axioms exists_no_zmod_cube
#print axioms exists_no_zmod_eight
#print axioms hasBadCurve_of_charP

end HartshorneC.Full
