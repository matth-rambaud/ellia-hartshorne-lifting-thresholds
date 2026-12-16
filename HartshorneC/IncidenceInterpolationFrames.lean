module

public import HartshorneC.IncidenceInterpolationConfiguration
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace HartshorneC.LineFrame

open scoped Matrix

variable {K : Type} [Field K]

theorem independent_iff_mulVec_injective (A : LineFrame K) :
    A.independent ↔ Function.Injective A.matrix.mulVec := by
  constructor
  · intro h x y heq
    have hz : A.matrix *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    rw [matrix_apply_coords] at hz
    obtain ⟨h0, h1⟩ := h _ _ hz
    funext j
    fin_cases j
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  · intro h s t hz
    have hm : A.matrix *ᵥ ![s, t] = A.matrix *ᵥ 0 := by
      rw [matrix_apply_coords, Matrix.mulVec_zero]
      exact hz
    exact ⟨congrFun (h hm) 0, congrFun (h hm) 1⟩

theorem HasRebase.independent {A B : LineFrame K} (h : A.HasRebase B) (hA : A.independent) :
    B.independent := by
  obtain ⟨Q, hQ, rfl⟩ := h
  rw [independent_iff_mulVec_injective] at hA ⊢
  intro x y heq
  simp only [matrix_rebase, ← Matrix.mulVec_mulVec] at heq
  exact Matrix.mulVec_injective_of_isUnit hQ (hA heq)

theorem HasRebase.frameSpan_eq {A B : LineFrame K} (h : A.HasRebase B) :
    A.frameSpan = B.frameSpan := by
  obtain ⟨Q, hQ, rfl⟩ := h
  ext v
  change (∃ x, A.matrix *ᵥ x = v) ↔ ∃ x, (A.rebase Q).matrix *ᵥ x = v
  simp only [matrix_rebase, ← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hQ x
    exact ⟨y, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨Q *ᵥ x, hx⟩

/-- A nonzero vector on the line can be used as its first basis vector. -/
theorem exists_rebase_with_first {A : LineFrame K} {v : Fin 4 → K}
    (hv : v ≠ 0) (hmem : v ∈ A.frameSpan) :
    ∃ a : Fin 4 → K, A.HasRebase ⟨v, a⟩ := by
  obtain ⟨s, t, h⟩ := (A.mem_frameSpan_iff _).mp hmem
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by
      intro ht
      apply hv
      rw [← h]
      simp [atCoords, hs, ht]
    let Q : Matrix (Fin 2) (Fin 2) K := !![s, 1; t, 0]
    have hQ : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (by
      simp [Q, Matrix.det_fin_two, ht])
    refine ⟨A.first, Q, hQ, ?_⟩
    apply (Function.LeftInverse.injective ofMatrix_matrix)
    rw [matrix_rebase]
    ext i j
    fin_cases j
    · simpa [Q, Matrix.mul_apply, Fin.sum_univ_two, atCoords, mul_comm] using congrFun h i
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  · let Q : Matrix (Fin 2) (Fin 2) K := !![s, 0; t, 1]
    have hQ : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (by
      simp [Q, Matrix.det_fin_two, hs])
    refine ⟨A.second, Q, hQ, ?_⟩
    apply (Function.LeftInverse.injective ofMatrix_matrix)
    rw [matrix_rebase]
    ext i j
    fin_cases j
    · simpa [Q, Matrix.mul_apply, Fin.sum_univ_two, atCoords, mul_comm] using congrFun h i
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two distinct line spans meeting at a specified nonzero vector admit
simultaneous coordinates in which they are the first two coordinate lines. -/
theorem exists_pair_coordinates {A B : LineFrame K} {v : Fin 4 → K}
    (hA : A.independent) (hv : v ≠ 0)
    (hvA : v ∈ A.frameSpan) (hvB : v ∈ B.frameSpan) (hBA : ¬ B.frameSpan ≤ A.frameSpan) :
    ∃ M : Matrix (Fin 4) (Fin 4) K, IsUnit M ∧
      ((axisU (R := K)).transform M).frameSpan = A.frameSpan ∧
      ((LineFrame.star (R := K)).transform M).frameSpan = B.frameSpan := by
  obtain ⟨a, ha⟩ := exists_rebase_with_first hv hvA
  obtain ⟨b, hb⟩ := exists_rebase_with_first hv hvB
  have haA : a ∈ A.frameSpan := ha.frameSpan_eq.symm ▸ (⟨v, a⟩ : LineFrame K).second_mem_frameSpan
  have hbNot : b ∉ A.frameSpan := by
    intro hbA
    apply hBA
    rw [hb.frameSpan_eq]
    intro z hz
    obtain ⟨s, t, rfl⟩ := ((⟨v, b⟩ : LineFrame K).mem_frameSpan_iff _).mp hz
    exact A.frameSpan.add_mem (A.frameSpan.smul_mem s hvA) (A.frameSpan.smul_mem t hbA)
  let T : Matrix (Fin 4) (Fin 3) K := (Matrix.of ![v, a, b]).transpose
  let V := LinearMap.range T.mulVecLin
  have hV : V ≠ ⊤ := by
    intro hTop
    have h := LinearMap.finrank_range_le T.mulVecLin
    change Module.finrank K V ≤ Module.finrank K (Fin 3 → K) at h
    rw [hTop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  have hwExists : ∃ w, w ∉ V := by
    by_contra! h
    apply hV
    exact top_unique fun w _ => h w
  obtain ⟨w, hw⟩ := hwExists
  let M : Matrix (Fin 4) (Fin 4) K := (Matrix.of ![v, a, b, w]).transpose
  have kernel (c : Fin 4 → K) (hc : M *ᵥ c = 0) : c = 0 := by
    have hvec : c 0 • v + c 1 • a + c 2 • b + c 3 • w = 0 := by
      funext i
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using congrFun hc i
    have hc3 : c 3 = 0 := by
      by_contra h3
      have hin : c 0 • v + c 1 • a + c 2 • b ∈ V := by
        refine ⟨![c 0, c 1, c 2], ?_⟩
        funext i
        simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
      apply hw
      apply (V.smul_mem_iff h3).mp
      rw [eq_neg_of_add_eq_zero_right hvec]
      exact V.neg_mem hin
    simp only [hc3, zero_smul, add_zero] at hvec
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hin := A.frameSpan.add_mem (A.frameSpan.smul_mem (c 0) hvA)
        (A.frameSpan.smul_mem (c 1) haA)
      apply hbNot
      apply (A.frameSpan.smul_mem_iff h2).mp
      rw [eq_neg_of_add_eq_zero_right hvec]
      exact A.frameSpan.neg_mem hin
    simp only [hc2, zero_smul, add_zero] at hvec
    obtain ⟨hc0, hc1⟩ := ha.independent hA (c 0) (c 1) hvec
    funext j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  have hM : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y h
    apply sub_eq_zero.mp
    apply kernel
    rw [Matrix.mulVec_sub, h, sub_self])
  have hLeft : (axisU (R := K)).transform M = (⟨v, a⟩ : LineFrame K) := by
    apply (Function.LeftInverse.injective ofMatrix_matrix)
    rw [matrix_transform]
    ext i j
    fin_cases j <;> simp [M, Matrix.mul_apply, axisU, Fin.sum_univ_four]
  have hRight : (LineFrame.star (R := K)).transform M = (⟨v, b⟩ : LineFrame K) := by
    apply (Function.LeftInverse.injective ofMatrix_matrix)
    rw [matrix_transform]
    ext i j
    fin_cases j <;> simp [M, Matrix.mul_apply, LineFrame.star, Fin.sum_univ_four]
  exact ⟨M, hM, hLeft.symm ▸ ha.frameSpan_eq.symm, hRight.symm ▸ hb.frameSpan_eq.symm⟩

end HartshorneC.LineFrame
