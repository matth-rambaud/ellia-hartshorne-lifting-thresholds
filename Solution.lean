module

public import HartshorneC

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Every smooth space curve over the field of two elements admits a smooth
embedded lift of relative dimension one modulo four. -/
theorem smooth_lift_mod_four {C : Scheme} (i : C ⟶ P3 (.of (ZMod 2)))
    (hi : IsClosedImmersion i)
    (hs : SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))))
    (red : ZMod 4 →+* ZMod 2) :
    ∃ (X : Scheme) (j : X ⟶ P3 (.of (ZMod 4))) (u : C ⟶ X),
      IsClosedImmersion j ∧ SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod 4))) ∧
      IsPullback u i j (ambientMap (CommRingCat.ofHom red)) := by
  exact exists_smooth_space_curve_mod_four i red

/-- Every prime has a smooth geometrically integral space curve whose flat embedded lifts
exist exactly through length two at `p = 2` and through length one at odd primes. -/
theorem finite_witt_lengths (p : ℕ) (hp : p.Prime) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ (n : ℕ), 0 < n → ∀ red : ZMod (p ^ n) →+* ZMod p,
        (HasFlatEmbeddedLift i (CommRingCat.ofHom red) ↔ n ≤ if p = 2 then 2 else 1) := by
  by_cases h₂ : p = 2
  · subst p
    obtain ⟨C, i, hC, hi, hs, hg, h, -⟩ := exists_prime_two_exact_lift_thresholds
    exact ⟨C, i, hC, hi, hs, hg, fun n _ red => by simpa using h n red⟩
  obtain ⟨C, i, hC, hi, hs, hg, hno⟩ := odd_prime_square_geometrically_integral p hp h₂
  refine ⟨C, i, hC, hi, hs, hg, ?_⟩
  intro n hn red
  simp only [h₂, ↓reduceIte]
  constructor
  · intro hlift
    by_contra! h
    let s : ZMod (p ^ 2) →+* ZMod p :=
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    exact hno s (hlift.zmod_restrict h s)
  · intro h
    obtain rfl : n = 1 := by omega
    revert red
    rw [pow_one]
    intro red
    obtain rfl : red = RingHom.id _ := Subsingleton.elim _ _
    have : SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) := hs
    have : Smooth (i ≫ structureMap (.of (ZMod p))) :=
      SmoothOfRelativeDimension.smooth 1 _
    refine ⟨C, i, 𝟙 C, hi, inferInstance, ?_⟩
    change IsPullback (𝟙 C) i i (ambientMap (𝟙 _))
    rw [OddGrid.ambient_id]
    exact IsPullback.id_horiz i

end HartshorneC

#print axioms HartshorneC.smooth_lift_mod_four
#print axioms HartshorneC.finite_witt_lengths
