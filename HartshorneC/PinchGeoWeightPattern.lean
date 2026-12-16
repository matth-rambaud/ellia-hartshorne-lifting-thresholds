module

public import HartshorneC.PinchGeoShorten

@[expose] public noncomputable section

open Set TopologicalSpace
open IrreducibleCloseds (closureSingleton)

namespace HartshorneC

variable {X : Type} [TopologicalSpace X]

/-- At each pair of weights, require no vanishing, the first vanishing, or
both vanishing, with the corresponding number of dimension cuts. -/
def PinchWeightPattern (U : Set X) : Set X → ℕ → List (Set X × Set X) → Prop
  | D, b, [] => PinchChainBound (D ∩ U) b
  | D, b, (F, H) :: ws =>
    PinchWeightPattern U D b ws ∧ PinchWeightPattern U (F ∩ D) (b - 1) ws ∧
      PinchWeightPattern U (H ∩ (F ∩ D)) (b - 2) ws

theorem pinch_exists_component_cut_sub [NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    {D U : Set X} (hD : IsClosed D) (hU : IsOpen U) {r : ℕ}
    (hbound : PinchChainBound (D ∩ U) r) :
    ∃ T : Finset X, (∀ x ∈ T, x ∈ D ∩ U ∧ IsClosed ({x} : Set X)) ∧
      ∀ B : Set X, IsClosed B → (∀ x ∈ T, x ∉ B) →
        PinchChainBound (B ∩ (D ∩ U)) (r - 1) := by
  cases r with
  | zero =>
    exact ⟨∅, by simp, fun B _ _ => hbound.mono (inter_subset_right (s := B))⟩
  | succ r =>
    exact pinch_exists_component_cut hD hU hbound

theorem pinch_exists_pair_pattern_tests [NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    {U D : Set X} (hD : IsClosed D) (hU : IsOpen U) (b : ℕ)
    (ws : List (Set X × Set X)) (hw : ∀ w ∈ ws, IsClosed w.1 ∧ IsClosed w.2)
    (hb : PinchWeightPattern U D b ws) :
    ∃ Tf : Finset X, (∀ x ∈ Tf, IsClosed ({x} : Set X)) ∧
      ∀ F : Set X, IsClosed F → (∀ x ∈ Tf, x ∉ F) →
        ∃ Th : Finset X, (∀ x ∈ Th, x ∈ F ∧ IsClosed ({x} : Set X)) ∧
          ∀ H : Set X, IsClosed H → (∀ x ∈ Th, x ∉ H) →
            PinchWeightPattern U D b (ws ++ [(F, H)]) := by
  classical
  induction ws generalizing D b with
  | nil =>
    obtain ⟨T, hT, hcut⟩ := pinch_exists_component_cut_sub hD hU hb
    refine ⟨T, fun x hx => (hT x hx).2, ?_⟩
    intro F hF hav
    have hh : PinchChainBound ((F ∩ D) ∩ U) (b - 1) :=
      (hcut F hF hav).mono (fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩)
    obtain ⟨T', hT', hcut'⟩ := pinch_exists_component_cut_sub (hF.inter hD) hU hh
    refine ⟨T', fun x hx => ⟨(hT' x hx).1.1.1, (hT' x hx).2⟩, ?_⟩
    intro H hH hav'
    change PinchChainBound (D ∩ U) b ∧ PinchChainBound ((F ∩ D) ∩ U) (b - 1) ∧
      PinchChainBound ((H ∩ (F ∩ D)) ∩ U) (b - 2)
    have he : b - 1 - 1 = b - 2 := by omega
    refine ⟨hb, hh, ?_⟩
    rw [← he]
    exact (hcut' H hH hav').mono fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩
  | cons w ws ih =>
    obtain ⟨F₀, H₀⟩ := w
    have hw₀ := hw (F₀, H₀) (List.mem_cons_self ..)
    have hws : ∀ w ∈ ws, IsClosed w.1 ∧ IsClosed w.2 := fun w hw' =>
      hw w (List.mem_cons_of_mem _ hw')
    change PinchWeightPattern U D b ws ∧ PinchWeightPattern U (F₀ ∩ D) (b - 1) ws ∧
      PinchWeightPattern U (H₀ ∩ (F₀ ∩ D)) (b - 2) ws at hb
    obtain ⟨T₁, hT₁, hstep₁⟩ := ih hD b hws hb.1
    obtain ⟨T₂, hT₂, hstep₂⟩ := ih (hw₀.1.inter hD) (b - 1) hws hb.2.1
    obtain ⟨T₃, hT₃, hstep₃⟩ := ih (hw₀.2.inter (hw₀.1.inter hD)) (b - 2) hws hb.2.2
    refine ⟨T₁ ∪ T₂ ∪ T₃, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_union.mp hx).elim (hT₁ x) (hT₂ x)
      · exact hT₃ x hx
    · intro F hF hav
      obtain ⟨T₁', hT₁', hstep₁'⟩ := hstep₁ F hF fun x hx =>
        hav x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      obtain ⟨T₂', hT₂', hstep₂'⟩ := hstep₂ F hF fun x hx =>
        hav x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      obtain ⟨T₃', hT₃', hstep₃'⟩ := hstep₃ F hF fun x hx =>
        hav x (Finset.mem_union_right _ hx)
      refine ⟨T₁' ∪ T₂' ∪ T₃', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_union.mp hx).elim (hT₁' x) (hT₂' x)
        · exact hT₃' x hx
      · intro H hH hav'
        exact ⟨hstep₁' H hH fun x hx =>
            hav' x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
          hstep₂' H hH fun x hx =>
            hav' x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)),
          hstep₃' H hH fun x hx => hav' x (Finset.mem_union_right _ hx)⟩

/-- Count a zero of a first weight once and a simultaneous zero twice. -/
noncomputable def pinchWeightLoss (x : X) (ws : List (Set X × Set X)) : ℕ := by
  classical
  exact (ws.map fun w => if x ∈ w.1 then (if x ∈ w.2 then 2 else 1) else 0).sum

theorem PinchWeightPattern.bound_at {U D : Set X} {b : ℕ} {ws : List (Set X × Set X)}
    (hb : PinchWeightPattern U D b ws) {x : X} (hx : x ∈ D ∩ U)
    (t : LTSeries (IrreducibleCloseds X)) (ht : t.last = closureSingleton x) :
    t.length < b - pinchWeightLoss x ws := by
  classical
  induction ws generalizing D b with
  | nil => simpa [pinchWeightLoss] using hb x hx t ht
  | cons w ws ih =>
    obtain ⟨F, H⟩ := w
    by_cases hF : x ∈ F
    · by_cases hH : x ∈ H
      · have hb' := ih hb.2.2 ⟨⟨hH, hF, hx.1⟩, hx.2⟩
        simp [pinchWeightLoss, hF, hH] at hb' ⊢
        omega
      · have hb' := ih hb.2.1 ⟨⟨hF, hx.1⟩, hx.2⟩
        simp [pinchWeightLoss, hF, hH] at hb' ⊢
        omega
    · have hb' := ih hb.1 hx
      simpa [pinchWeightLoss, hF] using hb'

#print axioms pinch_exists_pair_pattern_tests

end HartshorneC
