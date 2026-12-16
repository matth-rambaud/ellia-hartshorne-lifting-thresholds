module

public import HartshorneC.IncidenceRealizationGrid

@[expose] public section

namespace HartshorneC

variable {K β : Type*}

private theorem injOn_update_insert [DecidableEq β] {s : Finset β} {j : β} (hj : j ∉ s)
    {f : β → K} {v : K} (hf : Set.InjOn f s) (hv : ∀ i ∈ s, v ≠ f i) :
    Set.InjOn (Function.update f j v) (↑(insert j s) : Set β) := by
  intro i hi k hk h
  simp only [Finset.mem_coe, Finset.mem_insert] at hi hk
  have ne_new (a : β) (ha : a ∈ s) : a ≠ j := fun h => hj (h ▸ ha)
  rcases hi with rfl | hi <;> rcases hk with rfl | hk
  · rfl
  · exact (hv k hk (by simpa [Function.update, ne_new k hk] using h)).elim
  · exact (hv i hi (by simpa [Function.update, ne_new i hi] using h.symm)).elim
  · exact hf hi hk (by simpa [Function.update, ne_new i hi, ne_new k hk] using h)

variable [Field K]

/-- Over an infinite field, nonzero scalars can simultaneously separate the
two diagonal entries of a finite family of scaled triangular matrices. -/
theorem exists_graph_scalars [Finite β] [Infinite K] (a : β → K) (ha : ∀ i, a i ≠ 0) :
    ∃ scale : β → K, (∀ i, scale i ≠ 0) ∧ Function.Injective scale ∧
      Function.Injective (fun i => scale i * a i) := by
  classical
  let : Fintype β := Fintype.ofFinite β
  have aux (s : Finset β) :
      ∃ scale : β → K, (∀ i ∈ s, scale i ≠ 0) ∧ Set.InjOn scale s ∧
        Set.InjOn (fun i => scale i * a i) s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨scale, hScaleNeZero, hScaleInjective, hdiag⟩ := ih
      let used := insert 0 ((s.image scale) ∪ s.image (fun i => scale i * a i / a j))
      obtain ⟨v, hv⟩ := used.exists_notMem
      have hv₀ : v ≠ 0 := by
        intro h
        exact hv (by simp [used, h])
      have fresh (i : β) (hi : i ∈ s) : v ≠ scale i := by
        intro h
        have hm : scale i ∈ s.image scale := Finset.mem_image_of_mem scale hi
        exact hv (by simp [used, h, hm])
      have diag_fresh (i : β) (hi : i ∈ s) : v * a j ≠ scale i * a i := by
        intro h
        have heq := (eq_div_iff (ha j)).mpr h
        have hm : scale i * a i / a j ∈ s.image (fun i => scale i * a i / a j) :=
          Finset.mem_image_of_mem _ hi
        exact hv (by simp [used, heq, hm])
      have diag_update :
          (fun i => Function.update scale j v i * a i) =
            Function.update (fun i => scale i * a i) j (v * a j) := by
        funext i
        by_cases h : i = j <;> simp [Function.update, h]
      refine ⟨Function.update scale j v, ?_, injOn_update_insert hj hScaleInjective fresh, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa using hv₀
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          simpa [Function.update, hij] using hScaleNeZero i hi
      · rw [diag_update]
        exact injOn_update_insert hj hdiag diag_fresh
  obtain ⟨scale, hScaleNeZero, hScaleInjective, hdiag⟩ := aux Finset.univ
  exact ⟨scale, fun i => hScaleNeZero i (Finset.mem_univ _),
    fun _ _ h => hScaleInjective (Finset.mem_univ _) (Finset.mem_univ _) h,
    fun _ _ h => hdiag (Finset.mem_univ _) (Finset.mem_univ _) h⟩

theorem AffinePrimeGrid.exists_graph_scalars {p : ℕ} [Finite (ZMod p)] [Infinite K]
    {ι : ZMod p →+* K} (A : AffinePrimeGrid ι) :
    ∃ scale : PrimeLine p → K, (∀ L, scale L ≠ 0) ∧ Function.Injective scale ∧
      Function.Injective (fun L => scale L * A.slope L) :=
  HartshorneC.exists_graph_scalars A.slope A.slope_ne_zero

end HartshorneC
