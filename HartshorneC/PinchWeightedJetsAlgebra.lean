module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

open Set Submodule

namespace HartshorneC.PinchWeightedJets

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}

abbrev shortened (g : Fin n → V) (v : V) (A B : Fin n → K) (i : Fin n) : V :=
  A i • g i + B i • v

/-- All shortened vectors lie in the original span. -/
theorem shortened_span_le (g : Fin n → V) (v : V) (A B : Fin n → K) :
    span K (range (shortened g v A B)) ≤ span K (insert v (range g)) :=
  span_le.mpr <| range_subset_iff.mpr fun i =>
    Submodule.add_mem _ (smul_mem _ _ (subset_span (mem_insert_of_mem _ (mem_range_self i))))
      (smul_mem _ _ (subset_span (mem_insert _ _)))

private theorem mem_of_shortened_mem {W : Submodule K V} (g : Fin n → V) (v : V)
    (A B : Fin n → K) (i : Fin n) (hA : A i ≠ 0) (hv : v ∈ W)
    (hi : shortened g v A B i ∈ W) : g i ∈ W := by
  have ha := smul_mem W (A i)⁻¹ (sub_mem hi (smul_mem W (B i) hv))
  simpa [shortened, smul_smul, inv_mul_cancel₀ hA] using ha

/-- When all leading coefficients are nonzero, adjoining the discarded vector
to the new span restores the original span. -/
theorem span_insert_shortened_eq (g : Fin n → V) (v : V) (A B : Fin n → K)
    (hA : ∀ i, A i ≠ 0) :
    span K (insert v (range (shortened g v A B))) = span K (insert v (range g)) := by
  apply le_antisymm
  · rw [span_insert]
    exact sup_le (span_le.mpr (singleton_subset_iff.mpr (subset_span (mem_insert _ _))))
      (shortened_span_le g v A B)
  · apply span_le.mpr
    rintro w (rfl | ⟨i, rfl⟩)
    · exact subset_span (mem_insert _ _)
    · exact mem_of_shortened_mem g v A B i (hA i) (subset_span (mem_insert _ _))
        (subset_span (mem_insert_of_mem _ (mem_range_self i)))

theorem finrank_span_range_bound {ι : Type*} [Fintype ι] (g : ι → V) :
    Module.finrank K (span K (range g)) ≤ Fintype.card ι := by
  classical
  exact (finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact Fintype.card_range_le g)

section Rank

open scoped Classical

variable [FiniteDimensional K V]

/-- At most one dimension is lost for the discarded vector and one for each
zero leading coefficient. If the discarded vector already lies in the
shortened span, only the zeros contribute to this bound. -/
theorem finrank_original_le_shortened_add (g : Fin n → V) (v : V) (A B : Fin n → K)
    [DecidablePred fun i => A i = 0] :
    let W := span K (range (shortened g v A B))
    Module.finrank K (span K (insert v (range g))) ≤
      Module.finrank K W + (Finset.univ.filter fun i => A i = 0).card +
        (if v ∈ W then 0 else 1) := by
  classical
  let W := span K (range (shortened g v A B))
  let I := Finset.univ.filter fun i => A i = 0
  let T := span K (range fun i : I => g i.val)
  have hT : Module.finrank K T ≤ I.card :=
    (finrank_span_range_bound (K := K) (fun i : I => g i.val)).trans_eq (Fintype.card_coe I)
  have hspan (S : Submodule K V) (hv : v ∈ S) (hW : W ≤ S) :
      span K (insert v (range g)) ≤ S ⊔ T := by
    apply span_le.mpr
    rintro w (rfl | ⟨i, rfl⟩)
    · exact (show S ≤ S ⊔ T from le_sup_left) hv
    · by_cases hi : A i = 0
      · exact (show T ≤ S ⊔ T from le_sup_right)
          (subset_span (mem_range_self (⟨i, by simp [I, hi]⟩ : I)))
      · exact (show S ≤ S ⊔ T from le_sup_left) (mem_of_shortened_mem g v A B i hi hv (hW (subset_span (mem_range_self i))))
  change Module.finrank K (span K (insert v (range g))) ≤
    Module.finrank K W + I.card + (if v ∈ W then 0 else 1)
  split
  · rename_i hv
    exact (Submodule.finrank_mono (hspan W hv le_rfl)).trans
      ((Submodule.finrank_add_le_finrank_add_finrank W T).trans (by omega))
  · let S := W ⊔ K ∙ v
    have hS : Module.finrank K S ≤ Module.finrank K W + 1 := by
      have hb := Submodule.finrank_add_le_finrank_add_finrank W (K ∙ v)
      have hs := finrank_span_range_bound (K := K) (fun _ : Unit => v)
      have he : range (fun _ : Unit => v) = {v} := by ext; simp
      rw [he, Fintype.card_unit] at hs
      change Module.finrank K ↥(W ⊔ K ∙ v) ≤ Module.finrank K W + 1
      omega
    exact (Submodule.finrank_mono (hspan S ((show K ∙ v ≤ S from le_sup_right) (subset_span (mem_singleton v))) le_sup_left)).trans
      ((Submodule.finrank_add_le_finrank_add_finrank S T).trans (by omega))

omit [FiniteDimensional K V] in
theorem discarded_mem_shortened_span (g : Fin n → V) (v : V) (A B : Fin n → K)
    (i : Fin n) (hA : A i = 0) (hB : B i ≠ 0) :
    v ∈ span K (range (shortened g v A B)) := by
  have hi := smul_mem (span K (range (shortened g v A B))) (B i)⁻¹
    (subset_span (mem_range_self i))
  simpa [shortened, hA, smul_smul, inv_mul_cancel₀ hB] using hi

/-- When the original rank is at most the number of retained vectors, at
most one nonzero correction is needed to preserve the entire span. -/
theorem exists_shortened_support (g : Fin n → V) (v : V)
    (hr : Module.finrank K (span K (insert v (range g))) ≤ n) :
    ∃ B : Fin n → K, (∀ i, B i = 0 ∨ B i = 1) ∧
      (∀ i j, B i ≠ 0 → B j ≠ 0 → i = j) ∧
      ∀ A C : Fin n → K, (∀ i, A i ≠ 0) → (∀ i, C i = 0 ↔ B i = 0) →
        span K (range (shortened g v A C)) = span K (insert v (range g)) := by
  classical
  by_cases hv : v ∈ span K (range g)
  · refine ⟨0, fun _ => Or.inl rfl, fun _ _ h _ => (h rfl).elim, ?_⟩
    intro A C hA hC
    have he : C = 0 := funext fun i => (hC i).mpr rfl
    subst C
    apply le_antisymm (shortened_span_le g v A 0)
    have hspan : span K (range g) ≤ span K (range (shortened g v A 0)) := by
      apply span_le.mpr
      refine range_subset_iff.mpr fun i => ?_
      have hi := smul_mem (span K (range (shortened g v A 0))) (A i)⁻¹
        (subset_span (mem_range_self i))
      simpa [shortened, smul_smul, inv_mul_cancel₀ (hA i)] using hi
    apply span_le.mpr
    rintro w (rfl | hw)
    · exact hspan hv
    · exact hspan (subset_span hw)
  have hdep : ¬ LinearIndependent K g := by
    intro hi
    have hd := finrank_span_eq_card hi
    rw [Fintype.card_fin] at hd
    have hle : span K (range g) ≤ span K (insert v (range g)) :=
      span_mono (subset_insert _ _)
    have he := Submodule.eq_of_le_of_finrank_le hle (hr.trans_eq hd.symm)
    exact hv (he ▸ subset_span (mem_insert _ _))
  rw [linearIndependent_iff_notMem_span] at hdep
  push Not at hdep
  obtain ⟨j, hj⟩ := hdep
  let B : Fin n → K := fun i => if i = j then 1 else 0
  refine ⟨B, fun i => by by_cases hi : i = j <;> simp [B, hi], ?_, ?_⟩
  · intro i k hi hk
    have hj₁ : i = j := by by_contra hn; exact hi (by simp [B, hn])
    have hj₂ : k = j := by by_contra hn; exact hk (by simp [B, hn])
    exact hj₁.trans hj₂.symm
  · intro A C hA hC
    let W := span K (range (shortened g v A C))
    have hg (i : Fin n) (hi : i ≠ j) : g i ∈ W := by
      have ha := smul_mem W (A i)⁻¹ (subset_span (mem_range_self i))
      have hzero := (hC i).mpr (by simp [B, hi])
      simpa [shortened, hzero, smul_smul, inv_mul_cancel₀ (hA i)] using ha
    have hg' : g j ∈ W := by
      apply (span_le.mpr _ : span K (g '' (univ \ {j})) ≤ W) hj
      rintro w ⟨i, hi, rfl⟩
      exact hg i hi.2
    have hv' : v ∈ W := by
      have hCj : C j ≠ 0 := fun hzero => (one_ne_zero : (1 : K) ≠ 0) (by simpa [B] using (hC j).mp hzero)
      have ha : shortened g v A C j - A j • g j ∈ W :=
        sub_mem (subset_span (mem_range_self j)) (smul_mem W (A j) hg')
      have hc := smul_mem W (C j)⁻¹ ha
      simpa [shortened, smul_smul, inv_mul_cancel₀ hCj] using hc
    apply le_antisymm (shortened_span_le g v A C)
    rw [← span_insert_shortened_eq g v A C hA]
    apply span_le.mpr
    rintro x (rfl | hx)
    · exact hv'
    · exact subset_span hx

/-- If all leading coefficients are nonzero and the original rank is at most
the retained length, a binary correction preserves the original span. -/
theorem exists_shortened_span_eq (g : Fin n → V) (v : V) (A : Fin n → K)
    (hA : ∀ i, A i ≠ 0) (hr : Module.finrank K (span K (insert v (range g))) ≤ n) :
    ∃ B : Fin n → K, (∀ i, B i = 0 ∨ B i = 1) ∧
      span K (range (shortened g v A B)) = span K (insert v (range g)) := by
  obtain ⟨B, hB, -, hspan⟩ := exists_shortened_support g v hr
  exact ⟨B, hB, hspan A B hA (fun _ => Iff.rfl)⟩

/-- At maximal original rank, every shortening with nonzero leading
coefficients retains rank `n` and omits the discarded vector. -/
theorem finrank_shortened_of_full_rank (g : Fin n → V) (v : V) (A B : Fin n → K)
    (hA : ∀ i, A i ≠ 0) (hr : Module.finrank K (span K (insert v (range g))) = n + 1) :
    Module.finrank K (span K (range (shortened g v A B))) = n ∧
      v ∉ span K (range (shortened g v A B)) := by
  classical
  have hle := finrank_span_range_bound (K := K) (shortened g v A B)
  rw [Fintype.card_fin] at hle
  have hbound := finrank_original_le_shortened_add g v A B
  have hfilter : Finset.univ.filter (fun i => A i = 0) = ∅ := by
    ext i
    simp [hA i]
  dsimp at hbound
  rw [hr, hfilter, Finset.card_empty, add_zero] at hbound
  split at hbound
  · omega
  · exact ⟨by omega, ‹_›⟩

end Rank

end HartshorneC.PinchWeightedJets
