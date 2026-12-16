module

public import HartshorneC.IncidencePrimeCurveJetSystem

@[expose] public noncomputable section

namespace HartshorneC.PrimeCurveJetSystem

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X] {κ : X → Type} [∀ x, Field (κ x)]
variable {p : ℕ} (P : PrimeCurveJetSystem p X κ)
variable [T0Space X] [NoetherianSpace X] [QuasiSober X] [IrreducibleSpace X] [JacobsonSpace X]

/-- Construct a new jet that is independent of the optional input except at
finitely many closed points, and that is nonzero at every zero of the input. -/
theorem exists_form_with_finite_badSingle (hp : p ≠ 0)
    (hdim : topologicalKrullDim X = 2) (u : Option P.WeightedForm)
    (hfinite : (P.initialBad u).Finite)
    (hclosed : ∀ x ∈ P.initialBad u, IsClosed ({x} : Set X)) :
    ∃ s : P.WeightedForm, (P.badSingle u s).Finite ∧
      (∀ x ∈ P.badSingle u s, IsClosed ({x} : Set X)) ∧
      ∀ x ∈ P.initialBad u, P.jetAt s x ≠ 0 := by
  classical
  let F := P.initialBad u
  let Fpts := hfinite.toFinset
  have hFpts (x : X) : x ∈ Fpts ↔ x ∈ F := hfinite.mem_toFinset
  have hFopen : IsOpen Fᶜ := (P.isClosed_initialBad u).isOpen_compl
  have hFproper : F ≠ univ := primeCurve_ne_univ_of_all_closed (by rw [hdim]; decide) hclosed
  obtain ⟨x₀, hx₀, hx₀closed⟩ := primeCurve_exists_closed_point hFopen.isLocallyClosed
    (Set.nonempty_compl.mpr hFproper)
  let Rw (x : X) (v : Fin 3 → κ x) :=
    (x ∈ F → v ≠ 0) ∧ (x = x₀ → v ∉ P.initialSpan u x)
  have hRw (x : X) : ∃ v, Rw x v := by
    by_cases h : x = x₀
    · subst x
      obtain ⟨v, hv⟩ := P.exists_jetOutside_one u x₀
      exact ⟨v, fun hx => (hx₀ hx).elim, fun _ => hv⟩
    · exact ⟨fun _ => 1, fun _ he => one_ne_zero (congrFun he 0), fun he => (h he).elim⟩
  obtain ⟨w, hw⟩ := P.exists_formMeeting (insert x₀ Fpts) (fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ hx₀closed)
      (fun h => hclosed x ((hFpts x).mp h))) Rw (fun x _ => hRw x)
  have hwF (x : X) (hx : x ∈ F) : P.jetAt w x ≠ 0 :=
    (hw x (Finset.mem_insert_of_mem ((hFpts x).mpr hx))).1 hx
  let Z := P.badSingle u w
  have hxZ : x₀ ∉ Z := by
    rintro (h | h)
    · exact hx₀ h
    · exact (hw x₀ (Finset.mem_insert_self _ _)).2 rfl h
  have hZproper : Z ≠ univ := fun h => hxZ (h ▸ Set.mem_univ _)
  have hFZ : F ⊆ Z := P.initialBad_subset_badSingle _ _
  obtain ⟨TZ, hTZ, htestZ⟩ := exists_primeCurve_component_tests hdim.le
    (P.isClosed_badSingle u w) hZproper hFopen
  let Rt (x : X) (v : Fin 3 → κ x) :=
    v ∉ P.initialSpan u x ∧
      (x = x₀ → v ∉ P.initialSpan u x ⊔ Submodule.span (κ x) {P.jetAt w x})
  obtain ⟨t, ht⟩ := P.exists_formMeeting (insert x₀ TZ) (fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ hx₀closed) (fun h => (hTZ x h).2))
    Rt (fun x _ => by
      obtain ⟨v, hv⟩ := P.exists_jetOutside_two u x (P.jetAt w x)
      exact ⟨v, fun h => hv ((show P.initialSpan u x ≤
        P.initialSpan u x ⊔ Submodule.span (κ x) {P.jetAt w x} from le_sup_left) h), fun _ => hv⟩)
  let W := P.badDouble u w t
  have hxW : x₀ ∉ W := by
    rintro (h | h)
    · exact hxZ h
    · exact (ht x₀ (Finset.mem_insert_self _ _)).2 rfl h
  have hWproper : W ≠ univ := fun h => hxW (h ▸ Set.mem_univ _)
  let Sh := insert x₀ TZ
  obtain ⟨Bh, hBh⟩ := P.valueInterpolation Sh (fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ hx₀closed) (fun h => (hTZ x h).2))
  let d := Bh + 1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨h, hh⟩ := hBh d (Nat.le_succ _) (fun _ => 1)
  let V := P.zeroWeight h
  have hxV : x₀ ∉ V := by
    change P.value h x₀ ≠ 0
    rw [hh x₀ (Finset.mem_insert_self _ _)]
    exact one_ne_zero
  have hVproper : V ≠ univ := fun h => hxV (h ▸ Set.mem_univ _)
  obtain ⟨TV, hTV, htestV⟩ := exists_primeCurve_component_tests hdim.le
    (P.isClosed_zeroWeight h) hVproper (P.isClosed_badSingle u w).isOpen_compl
  obtain ⟨TW, hTW, htestW⟩ := exists_primeCurve_component_tests hdim.le
    (P.isClosed_badDouble u w t) hWproper
    ((P.isClosed_badSingle u w).union (P.isClosed_zeroWeight h)).isOpen_compl
  let Tb := Fpts ∪ TV ∪ TW
  have hTb (x : X) (hx : x ∈ Tb) : IsClosed ({x} : Set X) := by
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact hclosed x ((hFpts x).mp hx)
      · exact (hTV x hx).2
    · exact (hTW x hx).2
  obtain ⟨Bb, hBb⟩ := P.eventually_weightMeeting Tb hTb
  let j := Bb + w.1 + 1
  let c := t.1 + d * j
  have hlarge : Bb + w.1 ≤ c := by
    have h := Nat.le_mul_of_pos_left j hd
    dsimp [c, j] at *
    omega
  have hcut : w.1 + (c - w.1) = c := Nat.add_sub_of_le (by omega)
  let trial (x : X) (a : κ x) :=
    (P.value h x ^ j) ^ p • P.jetAt t x + a ^ p • P.jetAt w x
  let Rb (x : X) (a : κ x) :=
    (x ∈ F → trial x a ≠ 0) ∧
      (x ∈ TV ∨ x ∈ TW → trial x a ∉ P.initialSpan u x)
  have hRb (x : X) : ∃ a : κ x, Rb x a := by
    by_cases hxF : x ∈ F
    · have hnotV (hx : x ∈ TV) : False := (hTV x hx).1.2 (hFZ hxF)
      have hnotW (hx : x ∈ TW) : False := (hTW x hx).1.2 (Or.inl (hFZ hxF))
      obtain ⟨a, ha⟩ := exists_primeCurve_powCorrection p hp
        (⊥ : Submodule (κ x) (Fin 3 → κ x)) _ (P.jetAt w x)
        (by simpa only [Submodule.mem_bot] using hwF x hxF)
      exact ⟨a, fun _ => by simpa only [trial, Submodule.mem_bot] using ha,
        fun h => (h.elim hnotV hnotW).elim⟩
    · by_cases hxV : x ∈ TV
      · have hvalue : P.value h x = 0 := (hTV x hxV).1.1
        have hwx : P.jetAt w x ∉ P.initialSpan u x := fun he =>
          (hTV x hxV).1.2 (Or.inr he)
        refine ⟨1, fun hx => (hxF hx).elim, fun _ => ?_⟩
        simpa only [trial, hvalue, zero_pow (show j ≠ 0 by dsimp [j]; omega),
          zero_pow hp, zero_smul, one_pow, one_smul, zero_add] using hwx
      · by_cases hxW : x ∈ TW
        · have hwx : P.jetAt w x ∉ P.initialSpan u x := fun he =>
            (hTW x hxW).1.2 (Or.inl (Or.inr he))
          obtain ⟨a, ha⟩ := exists_primeCurve_powCorrection p hp (P.initialSpan u x)
            _ (P.jetAt w x) hwx
          exact ⟨a, fun hx => (hxF hx).elim, fun _ => ha⟩
        · exact ⟨0, fun hx => (hxF hx).elim, fun h => (h.elim hxV hxW).elim⟩
  obtain ⟨b, hb⟩ := hBb (c - w.1) (by omega) Rb (fun x _ => hRb x)
  let s : P.WeightedForm := ⟨c, P.formAdd (P.powSmul (P.weightPow h j) t.2)
    (P.regradeForm hcut (P.powSmul b w.2))⟩
  have hjet (x : X) : P.jetAt s x = trial x (P.value b x) := by
    simp [s, jetAt, trial, P.jet_formAdd, P.jet_powSmul, P.value_weightPow]
  have hS (x : X) (hx : x ∈ F) : P.jetAt s x ≠ 0 := by
    rw [hjet]
    exact (hb x (Finset.mem_union_left _ (Finset.mem_union_left _ ((hFpts x).mpr hx)))).1 hx
  let B := P.badSingle u s
  have hB := P.isClosed_badSingle u s
  have hBtestZ (x : X) (hx : x ∈ TZ) : x ∉ B := by
    rintro (hF' | hmem)
    · exact (hTZ x hx).1.2 hF'
    · have hwx : P.jetAt w x ∈ P.initialSpan u x :=
        ((hTZ x hx).1.1 : x ∈ P.badSingle u w).resolve_left (hTZ x hx).1.2
      have htx := (ht x (Finset.mem_insert_of_mem hx)).1
      have hval : P.value h x = 1 := hh x (Finset.mem_insert_of_mem hx)
      have hne : (P.value h x ^ j) ^ p ≠ 0 := by rw [hval, one_pow, one_pow]; exact one_ne_zero
      rw [hjet] at hmem
      exact primeCurve_smul_add_notMem (P.initialSpan u x) htx
        ((P.initialSpan u x).smul_mem _ hwx) hne hmem
  have hBtestV (x : X) (hx : x ∈ TV) : x ∉ B := by
    rintro (hF' | hmem)
    · exact (hTV x hx).1.2 (hFZ hF')
    · rw [hjet] at hmem
      exact (hb x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))).2 (Or.inl hx) hmem
  have hBtestW (x : X) (hx : x ∈ TW) : x ∉ B := by
    rintro (hF' | hmem)
    · exact (hTW x hx).1.2 (Or.inl (hFZ hF'))
    · rw [hjet] at hmem
      exact (hb x (Finset.mem_union_right _ hx)).2 (Or.inr hx) hmem
  obtain ⟨hfinZ, hclZ⟩ := htestZ B hB hBtestZ
  obtain ⟨hfinV, hclV⟩ := htestV B hB hBtestV
  obtain ⟨hfinW, hclW⟩ := htestW B hB hBtestW
  have hsub : B ⊆ F ∪ (B ∩ (Z ∩ Fᶜ)) ∪ (B ∩ (V ∩ Zᶜ)) ∪ (B ∩ (W ∩ (Z ∪ V)ᶜ)) := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact Or.inl (Or.inl (Or.inl hxF))
    by_cases hxZ : x ∈ Z
    · exact Or.inl (Or.inl (Or.inr ⟨hx, hxZ, hxF⟩))
    by_cases hxV : x ∈ V
    · exact Or.inl (Or.inr ⟨hx, hxV, hxZ⟩)
    by_cases hxW : x ∈ W
    · exact Or.inr ⟨hx, hxW, fun h => h.elim hxZ hxV⟩
    exfalso
    have htout : P.jetAt t x ∉
        P.initialSpan u x ⊔ Submodule.span (κ x) {P.jetAt w x} :=
      fun h => hxW (Or.inr h)
    let M := P.initialSpan u x ⊔ Submodule.span (κ x) {P.jetAt w x}
    have hwm : P.jetAt w x ∈ M :=
      (show Submodule.span (κ x) {P.jetAt w x} ≤ M from le_sup_right)
        (Submodule.subset_span (mem_singleton _))
    have hsm : P.jetAt s x ∈ M :=
      (show P.initialSpan u x ≤ M from le_sup_left) (hx.resolve_left hxF)
    rw [hjet] at hsm
    exact primeCurve_smul_add_notMem M htout (M.smul_mem _ hwm)
      (pow_ne_zero _ (pow_ne_zero _ hxV)) hsm
  refine ⟨s, (((hfinite.union hfinZ).union hfinV).union hfinW).subset hsub, ?_, hS⟩
  intro x hx
  rcases hsub hx with ((hxF | hxZ) | hxV) | hxW
  · exact hclosed x hxF
  · exact hclZ x hxZ
  · exact hclV x hxV
  · exact hclW x hxW

end HartshorneC.PrimeCurveJetSystem
