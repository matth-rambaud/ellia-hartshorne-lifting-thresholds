module

public import HartshorneC.IncidenceBertiniSurface
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial

variable {k K : Type} [Field k] [Field K] {p d : ℕ}

/-- In characteristic \(p\), this equation has the \(p\)-th powers of the input
forms as its ambient partial derivatives. -/
def primeForm (p : ℕ) (H : Fin 4 → Poly k) : Poly k :=
  ∑ i, X i * H i ^ p

theorem primeForm_homogeneous (H : Fin 4 → Poly k)
    (hH : ∀ i, (H i).IsHomogeneous d) :
    (primeForm p H).IsHomogeneous (d * p + 1) := by
  apply IsHomogeneous.sum
  intro i _
  simpa only [Nat.add_comm] using (isHomogeneous_X _ i).mul ((hH i).pow p)

theorem primeForm_map (f : k →+* K) (H : Fin 4 → Poly k) :
    MvPolynomial.map f (primeForm p H) = primeForm p (fun i => MvPolynomial.map f (H i)) := by
  simp [primeForm]

section Derivatives

variable [CharP k p]

@[simp] theorem pderiv_primeForm (H : Fin 4 → Poly k) (j : Fin 4) :
    pderiv j (primeForm p H) = H j ^ p := by
  have hpow (g : Poly k) : pderiv j (g ^ p) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (Poly k), CharP.cast_eq_zero, zero_smul]
  classical
  rw [primeForm, map_sum, Finset.sum_eq_single j]
  · rw [Derivation.leibniz, hpow, smul_zero, pderiv_X_self, smul_eq_mul, mul_one, zero_add]
  · intro i _ hi
    rw [Derivation.leibniz, hpow, smul_zero, pderiv_X_of_ne hi, smul_eq_mul, mul_zero, add_zero]
  · simp

theorem primeForm_not_vanishingGradient (f : k →+* K) (H : Fin 4 → Poly k)
    (v : Fin 4 → K) (h : ∃ j, eval v (MvPolynomial.map f (H j)) ≠ 0) :
    ¬ vanishingGradient (MvPolynomial.map f (primeForm p H)) v := by
  obtain ⟨j, hj⟩ := h
  intro hs
  have hz := hs.2 j
  rw [pderiv_map, pderiv_primeForm, map_pow, map_pow] at hz
  exact (pow_ne_zero p hj) hz

theorem primeForm_ne_zero (H : Fin 4 → Poly k)
    (h : ∃ j, H j ≠ 0) : primeForm p H ≠ 0 := by
  obtain ⟨j, hj⟩ := h
  intro hz
  have hp := pderiv_primeForm (p := p) H j
  rw [hz, map_zero] at hp
  exact (pow_ne_zero p hj) hp.symm

end Derivatives

namespace LineFrame

/-- A covector annihilates the polynomial vector after restriction to the line. -/
def annihilatesForms (L : LineFrame K) (a : Fin 4 → K) (H : Fin 4 → Poly K) : Prop :=
  ∑ i, C (a i) * L.lineGradedMap (H i) = 0

/-- The two rows of \(p\)-th roots of a frame annihilate the restricted polynomial vector. -/
def primeFormCompatible (L : LineFrame K) (p : ℕ) (H : Fin 4 → Poly K) : Prop :=
  ∃ a b : Fin 4 → K, (∀ j, a j ^ p = L.first j) ∧ (∀ j, b j ^ p = L.second j) ∧
    L.annihilatesForms a H ∧ L.annihilatesForms b H

variable [Fact p.Prime] [CharP K p]

theorem primeForm_mem_homogeneousIdeal (L : LineFrame K) (H : Fin 4 → Poly K)
    (h : L.primeFormCompatible p H) : primeForm p H ∈ L.homogeneousIdeal := by
  obtain ⟨a, b, ha, hb, hA, hB⟩ := h
  have hp (u : Fin 4 → K) (w : Fin 4 → K) (hu : ∀ i, u i ^ p = w i)
      (hz : L.annihilatesForms u H) :
      ∑ i, C (w i) * L.lineGradedMap (H i) ^ p = 0 := by
    have hf := congrArg (frobenius (MvPolynomial (Fin 2) K) p) hz
    simpa only [annihilatesForms, map_zero, map_sum, map_mul, frobenius_def,
      ← map_pow, hu] using hf
  change L.lineGradedMap.toRingHom (primeForm p H) = 0
  simp only [primeForm, map_sum, map_mul, map_pow]
  change ∑ i, L.lineGradedMap (X i) * L.lineGradedMap (H i) ^ p = 0
  simp only [lineGradedMap_X]
  calc
    _ = X 0 * (∑ i, C (L.first i) * L.lineGradedMap (H i) ^ p) +
        X 1 * (∑ i, C (L.second i) * L.lineGradedMap (H i) ^ p) := by
          simp only [coordImage, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ac_rfl
    _ = 0 := by rw [hp a L.first ha hA, hp b L.second hb hB]; simp

end LineFrame

/-- The polynomial-vector hypotheses needed to replace generic coefficients
in the containing-surface step. -/
theorem exists_primeForm_gradient_nonsingular_containing_forms
    [Fact p.Prime] [CharP k p] [CharP K p]
    {α : Type} (L : α → LineFrame K) (f : k →+* K)
    (H : Fin 4 → Poly k) (hH : ∀ j, (H j).IsHomogeneous d)
    (hL : ∀ a, (L a).primeFormCompatible p (fun j => MvPolynomial.map f (H j)))
    (hZ : ∀ (T : Type) [Field T] (g : k →+* T) (v : Fin 4 → T), v ≠ 0 →
      ∃ j, eval v (MvPolynomial.map g (H j)) ≠ 0) :
    ∃ F : Poly k, F ≠ 0 ∧ F.IsHomogeneous (d * p + 1) ∧
      (∀ a, MvPolynomial.map f F ∈ (L a).homogeneousIdeal) ∧
      ∀ (T : Type) [Field T] (g : k →+* T) (v : Fin 4 → T),
        v ≠ 0 → ¬ vanishingGradient (MvPolynomial.map g F) v := by
  refine ⟨primeForm p H, primeForm_ne_zero (p := p) H ?_,
    primeForm_homogeneous H hH, ?_, ?_⟩
  · let v : Fin 4 → k := fun _ => 1
    have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    obtain ⟨j, hj⟩ := hZ k (RingHom.id k) v hv
    exact ⟨j, fun h => hj (by rw [h, map_zero, map_zero])⟩
  · intro a
    rw [primeForm_map]
    exact (L a).primeForm_mem_homogeneousIdeal _ (hL a)
  · intro T _ g v hv
    exact primeForm_not_vanishingGradient g H v (hZ T g v hv)

end HartshorneC
