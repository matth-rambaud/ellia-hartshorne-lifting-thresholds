module

public import HartshorneC.Ramification

@[expose] public section

open AlgebraicGeometry CategoryTheory
namespace HartshorneC

/-- For e the valuation of p, a flat embedded lift already fails at length 2e+1. -/
def NoTwiceOrderLift (p : ℕ) {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K)
    (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    (red : R →+* K), Function.Surjective red →
    ∀ (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ (hπ : red π = 0),
      Associated (p : R) (π ^ e) →
      ¬ HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
        (CommRingCat.ofHom (truncRed red hπ (Nat.succ_pos (2 * e))))

end HartshorneC
