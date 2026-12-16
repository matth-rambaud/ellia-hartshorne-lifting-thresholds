module

public import HartshorneC.IncidenceBertiniTestForms
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace HartshorneC

open scoped Matrix
open MvPolynomial LineFrame

variable {k L α : Type} [Field k] [Field L] [Algebra k L]

private theorem map_id_frame (A : LineFrame k) : A.map (RingHom.id k) = A := by
  cases A
  rfl

theorem LineFrame.HasRebase.map_coefficients {A B : LineFrame k}
    (h : A.HasRebase B) (φ : k →+* L) : (A.map φ).HasRebase (B.map φ) := by
  obtain ⟨Q, hQ, rfl⟩ := h
  exact ⟨Q.map φ, hQ.map φ.mapMatrix, (map_rebase φ A Q).symm⟩

namespace LineFrame.UnitMinor

variable {A : LineFrame k}

/-- The two equations of a line still cut out its vector span after extending
the field. -/
theorem equations_vanish_iff_frameSpan (P : A.UnitMinor)
    {ℓ m : Fin 4} (hℓi : ℓ ≠ P.i) (hℓj : ℓ ≠ P.j)
    (hmi : m ≠ P.i) (hmj : m ≠ P.j) (hℓm : ℓ ≠ m) (φ : k →+* L) (v : Fin 4 → L) :
    ((P.equation ℓ : Poly k).eval₂ φ v = 0 ∧ (P.equation m : Poly k).eval₂ φ v = 0) ↔
      v ∈ (A.map φ).frameSpan := by
  have hid (q : grading k 1) :
      GradedRingHom.gradedAddHom (polyRed (RingHom.id k)) 1 q = q := by
    apply Subtype.ext
    exact MvPolynomial.map_id _
  let E := P.equationsOfReductions (RingHom.id k) hℓi hℓj hmi hmj hℓm
    (P.equation ℓ) (P.equation m) (hid _) (hid _)
  have hRebase : E.frame.HasRebase A := by
    simpa only [map_id_frame] using E.reduction
  rw [← (hRebase.map_coefficients φ).frameSpan_eq, mem_frameSpan_iff]
  exact E.toLineFormPair.eval₂_eq_zero_iff φ v

/-- A point outside the extended line can be separated by a linear form
over the original coefficient field. -/
theorem exists_base_separator (P : A.UnitMinor) (v : Fin 4 → L)
    (hv : v ∉ (A.map (algebraMap k L)).frameSpan) :
    ∃ q : grading k 1, (q : Poly k) ∈ A.homogeneousIdeal ∧ aeval v (q : Poly k) ≠ 0 := by
  obtain ⟨ℓ, m, hℓi, hℓj, hmi, hmj, hℓm⟩ := P.exists_nonpivot_pair
  have h := P.equations_vanish_iff_frameSpan hℓi hℓj hmi hmj hℓm (algebraMap k L) v
  by_cases hvℓ : aeval v (P.equation ℓ : Poly k) = 0
  · exact ⟨P.equation m, P.lineGradedMap_equation m,
      fun hvm => hv (h.mp ⟨hvℓ, hvm⟩)⟩
  · exact ⟨P.equation ℓ, P.lineGradedMap_equation ℓ, hvℓ⟩

/-- The selected two derivatives of the nonpivot equations form the identity
matrix at every point, including over an extension field. -/
theorem nonpivot_derivative_matrix (P : A.UnitMinor)
    {ℓ m : Fin 4} (hℓi : ℓ ≠ P.i) (hℓj : ℓ ≠ P.j)
    (hmi : m ≠ P.i) (hmj : m ≠ P.j) (hℓm : ℓ ≠ m) (v : Fin 4 → L) :
    (Matrix.of fun r i : Fin 2 => aeval v
      (pderiv (![ℓ, m] r) (P.equation (![ℓ, m] i) : Poly k))) = 1 := by
  ext r i
  fin_cases r <;> fin_cases i
  · simp [pderiv_homogeneous_one, linearFormCoefficients,
      P.equation_coeff_of_ne_pivots ℓ ℓ hℓi hℓj]
  · simp [pderiv_homogeneous_one, linearFormCoefficients,
      P.equation_coeff_of_ne_pivots m ℓ hℓi hℓj, hℓm.symm]
  · simp [pderiv_homogeneous_one, linearFormCoefficients,
      P.equation_coeff_of_ne_pivots ℓ m hmi hmj, hℓm]
  · simp [pderiv_homogeneous_one, linearFormCoefficients,
      P.equation_coeff_of_ne_pivots m m hmi hmj]

end LineFrame.UnitMinor

/-- A product of separators from the original field, padded by a nonzero
coordinate, covers any finite collection of lines missing the given point. -/
theorem exists_covering_weight (A : α → LineFrame k) (s : Finset α)
    (hA : ∀ i ∈ s, (A i).independent) (v : Fin 4 → L)
    (hv : ∀ i ∈ s, v ∉ ((A i).map (algebraMap k L)).frameSpan)
    (j : Fin 4) (hvj : v j ≠ 0) (d : ℕ) (hd : s.card ≤ d) :
    ∃ W : Poly k, W.IsHomogeneous d ∧ aeval v W ≠ 0 ∧
      ∀ i ∈ s, W ∈ (A i).homogeneousIdeal := by
  classical
  have ex (i : α) : ∃ q : grading k 1, i ∈ s →
      (q : Poly k) ∈ (A i).homogeneousIdeal ∧ aeval v (q : Poly k) ≠ 0 := by
    by_cases hi : i ∈ s
    · obtain ⟨P⟩ := (A i).nonempty_unitMinor_of_independent (hA i hi)
      obtain ⟨q, hq, hqv⟩ := P.exists_base_separator v (hv i hi)
      exact ⟨q, fun _ => ⟨hq, hqv⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose q hq using ex
  let W₀ := ∏ i ∈ s, (q i : Poly k)
  let W := W₀ * X j ^ (d - s.card)
  have hdeg₀ : W₀.IsHomogeneous s.card := by
    simpa using IsHomogeneous.prod s (fun i => (q i : Poly k)) (fun _ => 1)
      (fun i _ => (q i).property)
  refine ⟨W, ?_, ?_, ?_⟩
  · have h := hdeg₀.mul ((isHomogeneous_X (R := k) j).pow (d - s.card))
    simpa [Nat.add_sub_of_le hd] using h
  · have hW₀ : aeval v W₀ ≠ 0 := by
      dsimp [W₀]
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i hi => (hq i hi).2)
    simp only [W, map_mul, map_pow, aeval_X]
    exact mul_ne_zero hW₀ (pow_ne_zero _ hvj)
  · intro i hi
    have hW : W₀ ∈ (A i).homogeneousIdeal := by
      change (∏ j ∈ s, (q j : Poly k)) ∈ _
      rw [← Finset.mul_prod_erase s (fun j => (q j : Poly k)) hi]
      exact (A i).homogeneousIdeal.mul_mem_right _ (hq i hi).1
    exact (A i).homogeneousIdeal.mul_mem_right _ hW

end HartshorneC
