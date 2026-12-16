module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial BigOperators

variable {K α β : Type*} [Field K]

/-- Homogeneous interpolation data for a finite line arrangement. The labels
of the two branches at each node determine which factors to omit. -/
structure NodeInterpolationData (K α β : Type*) [Field K] where
  lineIdeal : α → Ideal (MvPolynomial (Fin 4) K)
  point : β → (Fin 4 → K)
  branch₁ : β → α
  branch₂ : β → α
  distinct : ∀ n, branch₁ n ≠ branch₂ n
  separator : ∀ n a, a ≠ branch₁ n → a ≠ branch₂ n →
    ∃ ℓ ∈ lineIdeal a, IsHomogeneous ℓ 1 ∧ eval (point n) ℓ ≠ 0
  padding : ∀ n, ∃ z, IsHomogeneous z 1 ∧ eval (point n) z ≠ 0
  offNode : ∀ n q, n ≠ q → ∃ a : α, a ≠ branch₁ n ∧ a ≠ branch₂ n ∧
    lineIdeal a ≤ RingHom.ker (eval (point q))

namespace NodeInterpolationData

abbrev Polynomial (K : Type*) [CommRing K] := MvPolynomial (Fin 4) K

def unionIdeal (D : NodeInterpolationData K α β) : Ideal (Polynomial K) :=
  ⨅ a, D.lineIdeal a

def pairIdeal (D : NodeInterpolationData K α β) (n : β) : Ideal (Polynomial K) :=
  D.lineIdeal (D.branch₁ n) ⊓ D.lineIdeal (D.branch₂ n)

def evaluationIdeal (D : NodeInterpolationData K α β) (n : β) : Ideal (Polynomial K) :=
  RingHom.ker (eval (D.point n))

instance (D : NodeInterpolationData K α β) (n : β) : (D.evaluationIdeal n).IsPrime :=
  RingHom.ker_isPrime _

theorem unionIdeal_le_pairIdeal (D : NodeInterpolationData K α β) (n : β) :
    D.unionIdeal ≤ D.pairIdeal n :=
  le_inf (iInf_le _ _) (iInf_le _ _)

section Finite

variable [Fintype α] [DecidableEq α]

/-- The components missing a given node. -/
def missing (D : NodeInterpolationData K α β) (n : β) : Finset α :=
  (Finset.univ.erase (D.branch₁ n)).erase (D.branch₂ n)

@[simp] theorem mem_missing (D : NodeInterpolationData K α β) (n : β) (a : α) :
    a ∈ D.missing n ↔ a ≠ D.branch₁ n ∧ a ≠ D.branch₂ n := by
  simp [missing, and_comm]

theorem card_missing (D : NodeInterpolationData K α β) (n : β) :
    (D.missing n).card = Fintype.card α - 2 := by
  have h₁ : D.branch₁ n ∈ Finset.univ := Finset.mem_univ _
  have h₂ : D.branch₂ n ∈ Finset.univ.erase (D.branch₁ n) := by
    simp [D.distinct n |>.symm]
  rw [missing, Finset.card_erase_of_mem h₂, Finset.card_erase_of_mem h₁, Finset.card_univ]
  omega

private theorem exists_separators (D : NodeInterpolationData K α β) (n : β) :
    ∃ ℓ : α → Polynomial K, ∀ a ∈ D.missing n,
      ℓ a ∈ D.lineIdeal a ∧ IsHomogeneous (ℓ a) 1 ∧ eval (D.point n) (ℓ a) ≠ 0 := by
  have sep (a : α) : ∃ ℓ : Polynomial K, a ∈ D.missing n →
      ℓ ∈ D.lineIdeal a ∧ IsHomogeneous ℓ 1 ∧ eval (D.point n) ℓ ≠ 0 := by
    by_cases h : a ∈ D.missing n
    · obtain ⟨ℓ, hm, hh, hn⟩ := D.separator n a ((D.mem_missing n a).mp h).1
        ((D.mem_missing n a).mp h).2
      exact ⟨ℓ, fun _ => ⟨hm, hh, hn⟩⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose ℓ hℓ using sep
  exact ⟨ℓ, hℓ⟩

private theorem prod_separators_mul_mem_union (D : NodeInterpolationData K α β) (n : β)
    {g : Polynomial K} (hg : g ∈ D.pairIdeal n) (ℓ : α → Polynomial K)
    (hℓ : ∀ a ∈ D.missing n, ℓ a ∈ D.lineIdeal a) :
    (∏ a ∈ D.missing n, ℓ a) * g ∈ D.unionIdeal := by
  apply Ideal.mem_iInf.mpr
  intro a
  by_cases ha : a ∈ D.missing n
  · rw [← Finset.mul_prod_erase (D.missing n) ℓ ha, mul_assoc]
    exact (D.lineIdeal a).mul_mem_right _ (hℓ a ha)
  · have hnot : ¬ (a ≠ D.branch₁ n ∧ a ≠ D.branch₂ n) :=
      fun h => ha ((D.mem_missing n a).mpr h)
    have hbranch : a = D.branch₁ n ∨ a = D.branch₂ n := by
      classical
      simpa only [ne_eq, not_and_or, not_not] using hnot
    rcases hbranch with h | h
    · rw [h]
      exact (D.lineIdeal (D.branch₁ n)).mul_mem_left _ hg.1
    · rw [h]
      exact (D.lineIdeal (D.branch₂ n)).mul_mem_left _ hg.2

/-- Localizing at a node's evaluation ideal removes every line outside its
two branches. -/
theorem map_pairIdeal_eq_unionIdeal_at_node (D : NodeInterpolationData K α β) (n : β)
    (S : Type*) [CommRing S] [Algebra (Polynomial K) S]
    [IsLocalization.AtPrime S (D.evaluationIdeal n)] :
    Ideal.map (algebraMap (Polynomial K) S) (D.pairIdeal n) =
      Ideal.map (algebraMap (Polynomial K) S) D.unionIdeal := by
  obtain ⟨ℓ, hℓ⟩ := D.exists_separators n
  let W := ∏ a ∈ D.missing n, ℓ a
  have hW : W ∈ (D.evaluationIdeal n).primeCompl := by
    change eval (D.point n) W ≠ 0
    dsimp [W]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun a ha => (hℓ a ha).2.2)
  have hUnit : IsUnit (algebraMap (Polynomial K) S W) :=
    IsLocalization.map_units S ⟨W, hW⟩
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro g hg
    rw [Ideal.mem_comap]
    apply (Ideal.unit_mul_mem_iff_mem _ hUnit).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (D.prod_separators_mul_mem_union n hg ℓ
      (fun a ha => (hℓ a ha).1))
  · exact Ideal.map_mono (D.unionIdeal_le_pairIdeal n)

/-- Extend a degree-at-most-two form on the two branches to a form of a common
degree in the union ideal. It agrees with the input in the node's ideal fibre
and vanishes in the ideal fibre at every other node. -/
theorem exists_node_interpolant_with_multiplier (D : NodeInterpolationData K α β) (n : β)
    {g : Polynomial K} {d t : ℕ} (hg : g ∈ D.pairIdeal n)
    (hdeg : IsHomogeneous g d) (hd : d ≤ 2) (ht : 2 * Fintype.card α - 2 ≤ t) :
    ∃ F : Polynomial K, IsHomogeneous F t ∧ F ∈ D.unionIdeal ∧
      F - g ∈ D.evaluationIdeal n * D.pairIdeal n ∧
      (∀ q, n ≠ q → F ∈ D.evaluationIdeal q * D.unionIdeal) ∧
      ∃ multiplier : Polynomial K, F = multiplier * g ∧ eval (D.point n) multiplier = 1 := by
  classical
  obtain ⟨ℓ, hℓ⟩ := D.exists_separators n
  obtain ⟨z, hz, hzNonzero⟩ := D.padding n
  let s := D.missing n
  let W := ∏ a ∈ s, ℓ a
  let r := t - (s.card * 2 + d)
  let weight := W ^ 2 * z ^ r
  let c := (eval (D.point n) weight)⁻¹
  let F := (C c * weight) * g
  have hCard : 2 ≤ Fintype.card α := by
    have := Fintype.card_le_of_injective
      (fun i : Bool => if i then D.branch₁ n else D.branch₂ n) (by
        intro a b hab
        cases a <;> cases b <;> simp_all [D.distinct n, (D.distinct n).symm])
    simpa using this
  have ht' : s.card * 2 + d ≤ t := by
    dsimp [s]
    rw [D.card_missing]
    omega
  have hW : IsHomogeneous W s.card := by
    simpa using IsHomogeneous.prod s ℓ (fun _ => 1) (fun a ha => (hℓ a ha).2.1)
  have hWEval : eval (D.point n) W ≠ 0 := by
    dsimp [W]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun a ha => (hℓ a ha).2.2)
  have hWeightEval : eval (D.point n) weight ≠ 0 := by
    simp only [weight, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hWEval) (pow_ne_zero _ hzNonzero)
  have normalized : eval (D.point n) (C c * weight) = 1 := by
    rw [map_mul, eval_C]
    exact inv_mul_cancel₀ hWeightEval
  have hDeg : IsHomogeneous F t := by
    have h := ((((hW.pow 2).mul (hz.pow r)).C_mul c).mul hdeg)
    rw [one_mul] at h
    convert h using 1
    dsimp [r]
    omega
  have hUnion : W * g ∈ D.unionIdeal :=
    D.prod_separators_mul_mem_union n hg ℓ (fun a ha => (hℓ a ha).1)
  have hFUnion : F ∈ D.unionIdeal := by
    have hf : F = (C c * W * z ^ r) * (W * g) := by dsimp [F, weight]; ring
    rw [hf]
    exact D.unionIdeal.mul_mem_left _ hUnion
  refine ⟨F, hDeg, hFUnion, ?_, ?_, C c * weight, rfl, normalized⟩
  · have hn : C c * weight - 1 ∈ D.evaluationIdeal n := by
      change eval (D.point n) (C c * weight - 1) = 0
      rw [map_sub, normalized, map_one, sub_self]
    have heq : F - g = (C c * weight - 1) * g := by dsimp [F]; ring
    rw [heq]
    exact Ideal.mul_mem_mul hn hg
  · intro q hq
    obtain ⟨a, ha₁, ha₂, haeval⟩ := D.offNode n q hq
    have ha : a ∈ s := (D.mem_missing n a).mpr ⟨ha₁, ha₂⟩
    let W' := ∏ b ∈ s.erase a, ℓ b
    have hFactor : W = ℓ a * W' := (Finset.mul_prod_erase s ℓ ha).symm
    have hEq : F = ℓ a * ((C c * W' * z ^ r) * (W * g)) := by
      calc
        F = (C c * (W * W) * z ^ r) * g := by dsimp [F, weight]; ring
        _ = (C c * ((ℓ a * W') * W) * z ^ r) * g := by rw [← hFactor]
        _ = ℓ a * ((C c * W' * z ^ r) * (W * g)) := by ring
    rw [hEq]
    exact Ideal.mul_mem_mul (haeval (hℓ a ha).1) (D.unionIdeal.mul_mem_left _ hUnion)

theorem exists_node_interpolant (D : NodeInterpolationData K α β) (n : β)
    {g : Polynomial K} {d t : ℕ} (hg : g ∈ D.pairIdeal n)
    (hdeg : IsHomogeneous g d) (hd : d ≤ 2) (ht : 2 * Fintype.card α - 2 ≤ t) :
    ∃ F : Polynomial K, IsHomogeneous F t ∧ F ∈ D.unionIdeal ∧
      F - g ∈ D.evaluationIdeal n * D.pairIdeal n ∧
      ∀ q, n ≠ q → F ∈ D.evaluationIdeal q * D.unionIdeal := by
  obtain ⟨F, hDeg, hUnion, hLocal, hOff, -⟩ :=
    D.exists_node_interpolant_with_multiplier n hg hdeg hd ht
  exact ⟨F, hDeg, hUnion, hLocal, hOff⟩

/-- Interpolate arbitrary linear combinations of two given generators at
each node, in any common degree at least twice the number of lines minus two. -/
theorem exists_interpolant [Fintype β] [DecidableEq β] (D : NodeInterpolationData K α β)
    (g : β → Fin 2 → Polynomial K) (degree : β → Fin 2 → ℕ)
    (hg : ∀ n i, g n i ∈ D.pairIdeal n)
    (hdeg : ∀ n i, IsHomogeneous (g n i) (degree n i))
    (hsmall : ∀ n i, degree n i ≤ 2) (c : β → Fin 2 → K)
    (t : ℕ) (ht : 2 * Fintype.card α - 2 ≤ t) :
    ∃ F : Polynomial K, IsHomogeneous F t ∧ F ∈ D.unionIdeal ∧
      ∀ n, F - (∑ i, C (c n i) * g n i) ∈ D.evaluationIdeal n * D.pairIdeal n := by
  classical
  have hlift (n : β) (i : Fin 2) := D.exists_node_interpolant n (hg n i)
    (hdeg n i) (hsmall n i) ht
  choose P hPdeg hPideal hPlocal hPoff using hlift
  let terms (n : β) := ∑ i, C (c n i) * P n i
  let F := ∑ n, terms n
  refine ⟨F, ?_, ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ (fun n _ =>
      IsHomogeneous.sum _ _ _ (fun i _ => (hPdeg n i).C_mul _))
  · exact D.unionIdeal.sum_mem (fun n _ =>
      D.unionIdeal.sum_mem (fun i _ => D.unionIdeal.mul_mem_left _ (hPideal n i)))
  · intro n
    let J := D.evaluationIdeal n * D.pairIdeal n
    have hLocal : terms n - (∑ i, C (c n i) * g n i) ∈ J := by
      simp only [terms, ← Finset.sum_sub_distrib, ← mul_sub]
      exact J.sum_mem (fun i _ => J.mul_mem_left _ (hPlocal n i))
    have hOff : ∑ q ∈ Finset.univ.erase n, terms q ∈ J := by
      apply J.sum_mem
      intro q hq
      apply J.sum_mem
      intro i _
      have hqn := (Finset.mem_erase.mp hq).1
      have hOff' := hPoff q i n hqn
      have hLe : D.evaluationIdeal n * D.unionIdeal ≤ J :=
        Ideal.mul_mono_right (D.unionIdeal_le_pairIdeal n)
      exact J.mul_mem_left _ (hLe hOff')
    change F - _ ∈ J
    dsimp [F]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ n), add_sub_assoc]
    exact J.add_mem hOff hLocal

end Finite
end NodeInterpolationData
end HartshorneC
