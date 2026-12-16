module

public import HartshorneC.IncidencePrimeCurveTwoJets
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace HartshorneC

open Set TopologicalSpace

/-- Align two positive powers with a sufficiently high third weight.
The second degree is one more than a multiple of the first. -/
theorem exists_primeCurve_aligned_degree
    (d₁ k a₁ a₂ a₃ B N : ℕ) (hd₁ : 0 < d₁) :
    ∃ (m e₁ e₂ e₃ : ℕ), N ≤ m ∧ 0 < e₁ ∧ 0 < e₂ ∧ B ≤ e₃ ∧
      a₁ + d₁ * e₁ = m ∧ a₂ + (d₁ * k + 1) * e₂ = m ∧ a₃ + e₃ = m := by
  let r := N + B + a₂ + a₃ + 1
  let s := a₁ + d₁ * r
  let e₂ := s - a₂
  let e₁ := r + k * e₂
  let m := a₁ + d₁ * e₁
  have hr : r ≤ d₁ * r := Nat.le_mul_of_pos_left r hd₁
  have hs : r ≤ s := hr.trans (Nat.le_add_left _ _)
  have hs' : a₂ + e₂ = s := Nat.add_sub_of_le (by dsimp [r] at hs; omega)
  have hm : m = s + (d₁ * k) * e₂ := by dsimp only [m, s, e₁]; ring
  have hsm : s ≤ m := by rw [hm]; exact Nat.le_add_right _ _
  refine ⟨m, e₁, e₂, m - a₃, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · dsimp [r] at hs
    omega
  · dsimp [e₁, r]
    omega
  · dsimp [e₂, r] at *
    omega
  · dsimp [r] at hs
    omega
  · rw [hm, add_mul, one_mul, ← hs']
    ac_rfl
  · exact Nat.add_sub_of_le (by dsimp [r] at hs; omega)

namespace PrimeCurveJetSystem

variable {X : Type} [TopologicalSpace X] {κ : X → Type} [∀ x, Field (κ x)]
variable {p : ℕ} (P : PrimeCurveJetSystem p X κ)
variable [T0Space X] [NoetherianSpace X] [QuasiSober X] [IrreducibleSpace X] [JacobsonSpace X]

/-- For arbitrarily large degrees the three-direction construction
produces a form whose first jet is nowhere zero. -/
theorem exists_high_form_jet_nonzero (hp : p ≠ 0)
    (hdim : topologicalKrullDim X = 2) (N : ℕ) :
    ∃ (m : ℕ) (s : P.Form m), N ≤ m ∧ ∀ x, P.jet s x ≠ 0 := by
  classical
  obtain ⟨v₃, h₃fin, h₃cl, _⟩ := P.exists_form_with_finite_badSingle hp hdim none
    Set.finite_empty (fun _ hx => (Set.notMem_empty _ hx).elim)
  have h₃fin' : (P.zeroJet v₃).Finite := by
    simpa [badSingle, initialBad, initialSpan, zeroJet] using h₃fin
  have h₃cl' (x : X) (hx : x ∈ P.zeroJet v₃) : IsClosed ({x} : Set X) :=
    h₃cl x (Or.inr (by simpa only [initialSpan, Submodule.mem_bot] using
      (show P.jetAt v₃ x = 0 from hx)))
  obtain ⟨v₂, h₂₃fin, h₂₃cl, h₂₃nz⟩ := P.exists_form_with_finite_badSingle hp hdim
    (some v₃) h₃fin' h₃cl'
  let Z := P.badSingle (some v₃) v₂
  have hZproper : Z ≠ univ := primeCurve_ne_univ_of_all_closed (by rw [hdim]; decide) h₂₃cl
  obtain ⟨x₀, hx₀, hx₀cl⟩ := primeCurve_exists_closed_point
    (P.isClosed_badSingle (some v₃) v₂).isOpen_compl.isLocallyClosed
    (Set.nonempty_compl.mpr hZproper)
  let W₂₃ (x : X) := P.initialSpan (some v₃) x ⊔ Submodule.span (κ x) {P.jetAt v₂ x}
  obtain ⟨v₁, h₁⟩ := P.exists_formMeeting {x₀}
    (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hx₀cl)
    (fun x v => v ∉ W₂₃ x) (fun x _ => P.exists_jetOutside_two (some v₃) x (P.jetAt v₂ x))
  let D := P.badDouble (some v₃) v₂ v₁
  have hxD : x₀ ∉ D := by
    rintro (hz | hv)
    · exact hx₀ hz
    · exact h₁ x₀ (Finset.mem_singleton_self _) hv
  have hDproper : D ≠ univ := fun h => hxD (h ▸ Set.mem_univ _)
  have hZD : Z ⊆ D := P.badSingle_subset_badDouble _ _ _
  obtain ⟨d₁, f₁, hd₁, hf₁, x₁, hx₁⟩ := P.vanishingWeight D
    (P.isClosed_badDouble (some v₃) v₂ v₁) hDproper
  let V₁ := P.zeroWeight f₁
  have hV₁proper : V₁ ≠ univ := fun h => hx₁ (show x₁ ∈ V₁ from h ▸ Set.mem_univ _)
  obtain ⟨T₁, hT₁, htest₁⟩ := exists_primeCurve_component_tests hdim.le
    (P.isClosed_zeroWeight f₁) hV₁proper isOpen_univ
  let S₂ := T₁ ∪ h₃fin'.toFinset
  obtain ⟨B₂, hB₂⟩ := P.valueInterpolation S₂ (fun x hx =>
    (Finset.mem_union.mp hx).elim (fun h => (hT₁ x h).2)
      (fun h => h₃cl' x (h₃fin'.mem_toFinset.mp h)))
  let k := B₂ + 1
  let d₂ := d₁ * k + 1
  have hd₂ : B₂ ≤ d₂ := by
    have h := Nat.le_mul_of_pos_left k hd₁
    dsimp [d₂, k] at *
    omega
  obtain ⟨f₂, hf₂⟩ := hB₂ d₂ hd₂ (fun _ => 1)
  let V₂ := P.zeroWeight f₂
  have htest₂ (x : X) (hx : x ∈ T₁) : x ∉ V₂ := by
    change P.value f₂ x ≠ 0
    rw [hf₂ x (Finset.mem_union_left _ hx)]
    exact one_ne_zero
  obtain ⟨hfin₁₂, hclosed₁₂⟩ := htest₁ V₂ (P.isClosed_zeroWeight f₂) htest₂
  have h₁₂ (x : X) (hx : x ∈ V₁ ∩ V₂) : x ∈ V₂ ∩ (V₁ ∩ univ) :=
    ⟨hx.2, hx.1, Set.mem_univ _⟩
  let T := Z ∪ (V₁ ∩ V₂)
  have hTfin : T.Finite := h₂₃fin.union (hfin₁₂.subset h₁₂)
  have hTclosed (x : X) (hx : x ∈ T) : IsClosed ({x} : Set X) :=
    hx.elim (h₂₃cl x) (fun h => hclosed₁₂ x (h₁₂ x h))
  obtain ⟨B₃, hB₃⟩ := P.eventually_weightMeeting hTfin.toFinset
    (fun x hx => hTclosed x (hTfin.mem_toFinset.mp hx))
  obtain ⟨m, e₁, e₂, e₃, hm, he₁, he₂, hB, h₁m, h₂m, h₃m⟩ :=
    exists_primeCurve_aligned_degree d₁ k v₁.1 v₂.1 v₃.1 B₃ N hd₁
  let g₁ := P.weightPow f₁ e₁
  let g₂ := P.weightPow f₂ e₂
  have hV₁ (x : X) : P.value g₁ x = 0 ↔ x ∈ V₁ := by
    change P.value (P.weightPow f₁ e₁) x = 0 ↔ P.value f₁ x = 0
    rw [P.value_weightPow]
    exact pow_eq_zero_iff (Nat.ne_of_gt he₁)
  have hV₂ (x : X) : P.value g₂ x = 0 ↔ x ∈ V₂ := by
    change P.value (P.weightPow f₂ e₂) x = 0 ↔ P.value f₂ x = 0
    rw [P.value_weightPow]
    exact pow_eq_zero_iff (Nat.ne_of_gt he₂)
  let trial (x : X) (b : κ x) :=
    P.value g₁ x ^ p • P.jetAt v₁ x + P.value g₂ x ^ p • P.jetAt v₂ x + b ^ p • P.jetAt v₃ x
  have hchoose (x : X) : ∃ b : κ x, trial x b ≠ 0 := by
    by_cases h3 : P.jetAt v₃ x = 0
    · have h2 : P.jetAt v₂ x ≠ 0 := h₂₃nz x h3
      have h1val : P.value g₁ x = 0 := (hV₁ x).mpr (hf₁ x (hZD (Or.inl h3)))
      have h2val : P.value g₂ x ≠ 0 := by
        intro he
        have hmem : x ∈ h₃fin'.toFinset := h₃fin'.mem_toFinset.mpr h3
        have hval := hf₂ x (Finset.mem_union_right _ hmem)
        exact one_ne_zero (hval.symm.trans ((hV₂ x).mp he))
      refine ⟨0, ?_⟩
      simpa only [trial, h1val, zero_pow hp, zero_smul, zero_add, add_zero] using
        smul_ne_zero (pow_ne_zero _ h2val) h2
    · simpa only [trial, Submodule.mem_bot] using exists_primeCurve_powCorrection p hp
        (⊥ : Submodule (κ x) (Fin 3 → κ x)) _ (P.jetAt v₃ x)
        (by simpa only [Submodule.mem_bot] using h3)
  obtain ⟨g₃, hg₃⟩ := hB₃ e₃ hB (fun x b => trial x b ≠ 0) (fun x _ => hchoose x)
  let s := P.formAdd (P.formAdd (P.regradeForm h₁m (P.powSmul g₁ v₁.2))
    (P.regradeForm h₂m (P.powSmul g₂ v₂.2))) (P.regradeForm h₃m (P.powSmul g₃ v₃.2))
  have hs (x : X) : P.jet s x = trial x (P.value g₃ x) := by
    simp only [s, P.jet_formAdd, P.jet_regradeForm, P.jet_powSmul, trial, jetAt]
  refine ⟨m, s, hm, fun x => ?_⟩
  by_cases hx : x ∈ T
  · rw [hs]
    exact hg₃ x (hTfin.mem_toFinset.mpr hx)
  · have hxZ : x ∉ Z := fun he => hx (Or.inl he)
    by_cases h1 : P.value g₁ x = 0
    · have h2 : P.value g₂ x ≠ 0 := fun he =>
        hx (Or.inr ⟨(hV₁ x).mp h1, (hV₂ x).mp he⟩)
      have hnot : P.jetAt v₂ x ∉ P.initialSpan (some v₃) x := fun he => hxZ (Or.inr he)
      have hmem : P.value g₃ x ^ p • P.jetAt v₃ x ∈ P.initialSpan (some v₃) x :=
        (P.initialSpan (some v₃) x).smul_mem _ (Submodule.subset_span (mem_singleton _))
      intro hz
      rw [hs] at hz
      simp only [trial, h1, zero_pow hp, zero_smul, zero_add] at hz
      exact primeCurve_smul_add_notMem _ hnot hmem (pow_ne_zero _ h2)
        (hz.symm ▸ (P.initialSpan (some v₃) x).zero_mem)
    · have hnot : P.jetAt v₁ x ∉ W₂₃ x := fun he => h1 ((hV₁ x).mpr (hf₁ x (Or.inr he)))
      have h₂ : P.jetAt v₂ x ∈ W₂₃ x :=
        (show Submodule.span (κ x) {P.jetAt v₂ x} ≤ W₂₃ x from le_sup_right)
          (Submodule.subset_span (mem_singleton _))
      have h₃ : P.jetAt v₃ x ∈ W₂₃ x :=
        (show P.initialSpan (some v₃) x ≤ W₂₃ x from le_sup_left)
          (Submodule.subset_span (mem_singleton _))
      intro hz
      simp only [hs, trial, add_assoc] at hz
      exact primeCurve_smul_add_notMem _ hnot
        ((W₂₃ x).add_mem ((W₂₃ x).smul_mem _ h₂) ((W₂₃ x).smul_mem _ h₃))
        (pow_ne_zero _ h1) (hz.symm ▸ (W₂₃ x).zero_mem)

end PrimeCurveJetSystem

end HartshorneC
