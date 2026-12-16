module

public import HartshorneC.IncidencePrimeSurfaceGeometric
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial

variable {k K : Type} [Field k] [Field K] {p d : ℕ}

namespace LineFrame

theorem annihilatesForms_add (L : LineFrame K) (a : Fin 4 → K) (H G : Fin 4 → Poly K)
    (hH : L.annihilatesForms a H) (hG : L.annihilatesForms a G) :
    L.annihilatesForms a (fun j => H j + G j) := by
  change ∑ j, C (a j) * L.lineGradedMap.toRingHom (H j + G j) = 0
  change ∑ j, C (a j) * L.lineGradedMap.toRingHom (H j) = 0 at hH
  change ∑ j, C (a j) * L.lineGradedMap.toRingHom (G j) = 0 at hG
  simp only [map_add, mul_add, Finset.sum_add_distrib]
  rw [hH, hG, add_zero]

theorem annihilatesForms_mul (L : LineFrame K) (a : Fin 4 → K) (H : Fin 4 → Poly K)
    (hH : L.annihilatesForms a H) (g : Poly K) :
    L.annihilatesForms a (fun j => g * H j) := by
  change ∑ j, C (a j) * L.lineGradedMap.toRingHom (g * H j) = 0
  rw [← mul_zero (L.lineGradedMap g), ← hH, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul]
  ac_rfl

variable [Fact p.Prime] [CharP K p]

/-- Iterating Frobenius preserves any annihilator equation whose coefficients
are fixed by that iterate. -/
theorem annihilatesForms_pow (L : LineFrame K) (a : Fin 4 → K) (H : Fin 4 → Poly K)
    (hH : L.annihilatesForms a H) (n : ℕ) (ha : ∀ j, a j ^ (p ^ n) = a j) :
    L.annihilatesForms a (fun j => H j ^ (p ^ n)) := by
  change ∑ j, C (a j) * L.lineGradedMap.toRingHom (H j) = 0 at hH
  have h := congrArg (iterateFrobenius (MvPolynomial (Fin 2) K) p n) hH
  have hp :
      ∑ j, C (a j) * L.lineGradedMap.toRingHom (H j) ^ (p ^ n) = 0 := by
    simpa only [map_zero, map_sum, map_mul, iterateFrobenius_def,
      ← map_pow, ha] using h
  change ∑ j, C (a j) * L.lineGradedMap.toRingHom (H j ^ (p ^ n)) = 0
  simpa only [map_pow] using hp

theorem primeFormCompatible_pow_card [Fintype K] (L : LineFrame K) (H : Fin 4 → Poly K)
    (h : L.primeFormCompatible p H) (m n : ℕ) (hcard : Fintype.card K = p ^ m) :
    L.primeFormCompatible p (fun j => H j ^ (Fintype.card K ^ n)) := by
  obtain ⟨a, b, ha, hb, hA, hB⟩ := h
  have hfixed (x : K) : x ^ (p ^ (m * n)) = x := by
    rw [pow_mul, ← hcard]
    exact FiniteField.pow_card_pow n x
  rw [hcard, ← pow_mul]
  exact ⟨a, b, ha, hb, L.annihilatesForms_pow a H hA (m * n) (fun j => hfixed (a j)),
    L.annihilatesForms_pow b H hB (m * n) (fun j => hfixed (b j))⟩

end LineFrame

variable [Fact p.Prime] [CharP k p] [CharP K p] [Fintype K]

/-- One polynomial vector with the prescribed line restrictions and no
projective zero produces equations of growing degree. -/
theorem exists_primeForm_gradient_nonsingular_containing_forms_pow_card
    {α : Type} (L : α → LineFrame K) (f : k →+* K)
    (H : Fin 4 → Poly k) (hH : ∀ j, (H j).IsHomogeneous d)
    (hL : ∀ a, (L a).primeFormCompatible p (fun j => MvPolynomial.map f (H j)))
    (hZ : ∀ v : Fin 4 → AlgebraicClosure k, v ≠ 0 → ∃ j, aeval v (H j) ≠ 0)
    (m n : ℕ) (hcard : Fintype.card K = p ^ m) :
    ∃ F : Poly k, F ≠ 0 ∧ F.IsHomogeneous (d * (Fintype.card K ^ n) * p + 1) ∧
      (∀ a, MvPolynomial.map f F ∈ (L a).homogeneousIdeal) ∧
      ∀ (T : Type) [Field T] (g : k →+* T) (v : Fin 4 → T),
        v ≠ 0 → ¬ vanishingGradient (MvPolynomial.map g F) v := by
  let e := Fintype.card K ^ n
  refine exists_primeForm_gradient_nonsingular_containing_forms_of_algebraicClosure
    L f (fun j => H j ^ e) (fun j => (hH j).pow e) ?_ ?_
  · intro a
    simpa only [map_pow] using
      (L a).primeFormCompatible_pow_card _ (hL a) m n hcard
  · intro v hv
    obtain ⟨j, hj⟩ := hZ v hv
    exact ⟨j, by rw [map_pow]; exact pow_ne_zero e hj⟩

/-- A positive-degree projectively nonvanishing polynomial vector yields
containing equations over the original coefficient field above any degree bound. -/
theorem exists_primeForm_gradient_nonsingular_containing_forms_large
    {α : Type} (L : α → LineFrame K) (f : k →+* K)
    (H : Fin 4 → Poly k) (hH : ∀ j, (H j).IsHomogeneous d) (hd : 0 < d)
    (hL : ∀ a, (L a).primeFormCompatible p (fun j => MvPolynomial.map f (H j)))
    (hZ : ∀ v : Fin 4 → AlgebraicClosure k, v ≠ 0 → ∃ j, aeval v (H j) ≠ 0)
    (N : ℕ) :
    ∃ (D : ℕ) (F : Poly k), N ≤ D ∧ F ≠ 0 ∧ F.IsHomogeneous D ∧
      (∀ a, MvPolynomial.map f F ∈ (L a).homogeneousIdeal) ∧
      ∀ (T : Type) [Field T] (g : k →+* T) (v : Fin 4 → T),
        v ≠ 0 → ¬ vanishingGradient (MvPolynomial.map g F) v := by
  obtain ⟨m, hp, hcard⟩ := FiniteField.card K p
  obtain ⟨F, hF⟩ := exists_primeForm_gradient_nonsingular_containing_forms_pow_card
    L f H hH hL hZ m N hcard
  refine ⟨_, F, ?_, hF⟩
  have hn : N < Fintype.card K ^ N := Nat.lt_pow_self Fintype.one_lt_card
  have h₁ := Nat.le_mul_of_pos_left (Fintype.card K ^ N) hd
  have h₂ := Nat.le_mul_of_pos_right (d * (Fintype.card K ^ N)) hp.pos
  omega

end HartshorneC
