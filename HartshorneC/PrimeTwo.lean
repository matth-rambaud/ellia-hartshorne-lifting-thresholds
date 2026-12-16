module

public import HartshorneC.PrimeResult
public import HartshorneC.PrimeThreshold
public import HartshorneC.IncidenceWittZModFinal

/-! Exact embedded lifting thresholds for one smooth space curve over
the field of two elements. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC

/-- A single smooth geometrically integral curve over the field of two
elements has embedded lifts exactly through length two over the
prime-power rings and through length `2e` over any mixed-characteristic
DVR of ramification index `e`, after any extension of the residue field. -/
theorem exists_prime_two_exact_lift_thresholds :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod 2))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod 2))) ∧
      (∀ (a : ℕ) (red : ZMod (2 ^ a) →+* ZMod 2),
        HasFlatEmbeddedLift i (CommRingCat.ofHom red) ↔ a ≤ 2) ∧
      (∀ {K R : Type} [Field K] [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
        (f : ZMod 2 →+* K) (red : R →+* K) (_hred : Function.Surjective red)
        {π : R} {e n : ℕ} (_hπ₀ : Irreducible π) (_he : 0 < e) (hπ : red π = 0)
        (_hval : Associated (2 : R) (π ^ e)) (hn : 0 < n),
        HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
          (CommRingCat.ofHom (truncRed red hπ hn)) ↔ n ≤ 2 * e) := by
  obtain ⟨C, i, hC, hi, hs, hg, hno, -⟩ := Full.exists_prime_counterexample 2
  let : IsClosedImmersion i := hi
  let : SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))) := hs
  let red₀ : ZMod (2 ^ 2) →+* ZMod 2 :=
    ZMod.castHom (dvd_pow_self 2 (by decide : 2 ≠ 0)) (ZMod 2)
  have hlift : HasFlatEmbeddedLift i (CommRingCat.ofHom red₀) :=
    hasFlatEmbeddedLift_zmod_four_of_smooth_curve i red₀
  refine ⟨C, i, hC, hi, hs, hg, fun a red => primeField_zmod_lift_iff hlift hno red, ?_⟩
  intro K R _ _ _ _ _ f red hred π e n hπ₀ he hπ hval hn
  exact primeField_trunc_lift_iff hlift hno f red hred hπ₀ he hπ hval hn

#print axioms exists_prime_two_exact_lift_thresholds

end HartshorneC
