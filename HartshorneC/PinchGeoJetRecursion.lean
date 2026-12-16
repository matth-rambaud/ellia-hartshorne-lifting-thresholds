module

public import HartshorneC.PinchGeoShorten
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Set TopologicalSpace

namespace HartshorneC

/-- Graded forms and weights with a first-jet product rule for powers of
weights in positive characteristic. -/
structure PinchWeightedJets (p : ℕ) (X : Type) (κ : X → Type) [∀ x, Field (κ x)]
    (V : X → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module (κ x) (V x)] where
  Weight : ℕ → Type
  Form : ℕ → Type
  value : ∀ {d}, Weight d → (x : X) → κ x
  jet : ∀ {d}, Form d → (x : X) → V x
  weightPow : ∀ {d}, Weight d → (e : ℕ) → Weight (d * e)
  value_weightPow : ∀ {d} (h : Weight d) e x, value (weightPow h e) x = value h x ^ e
  formZero : ∀ d, Form d
  jet_formZero : ∀ d x, jet (formZero d) x = 0
  formAdd : ∀ {d}, Form d → Form d → Form d
  jet_formAdd : ∀ {d} (s t : Form d) x, jet (formAdd s t) x = jet s x + jet t x
  powSmul : ∀ {d e}, Weight e → Form d → Form (d + e)
  jet_powSmul : ∀ {d e} (h : Weight e) (s : Form d) x,
    jet (powSmul h s) x = value h x ^ p • jet s x

namespace PinchWeightedJets

variable {p : ℕ} {X : Type} [TopologicalSpace X] {κ V : X → Type}
    [∀ x, Field (κ x)] [∀ x, AddCommGroup (V x)] [∀ x, Module (κ x) (V x)]
    (P : PinchWeightedJets p X κ V)

abbrev WeightedForm := Σ n, P.Form n

def jetAt (s : P.WeightedForm) (x : X) : V x := P.jet s.2 x

def span {n : ℕ} (g : Fin n → P.WeightedForm) (x : X) : Submodule (κ x) (V x) :=
  Submodule.span (κ x) (Set.range fun i => P.jetAt (g i) x)

def RankBound {n : ℕ} (S : Set X) (g : Fin n → P.WeightedForm) : Prop :=
  ∀ r, PinchChainBound {x | x ∈ S ∧ Module.finrank (κ x) (P.span g x) = r} r

/-- On the zero locus of one leading weight, replace the generators by a
smaller family with the same strict rank bounds. Away from this zero locus
the leading jet is independent of every jet in the smaller span. -/
def Shortening : Prop :=
  ∀ n (g : Fin (n + 1) → P.WeightedForm) (S : Set X),
    IsClosed S → P.RankBound S g →
    ∀ m : ℕ, 0 < m →
      ∃ (k : ℕ) (a : P.Weight (m * k + 1)) (v : P.WeightedForm)
        (g' : Fin n → P.WeightedForm),
        IsClosed (S ∩ {x | P.value a x = 0}) ∧
        P.RankBound (S ∩ {x | P.value a x = 0}) g' ∧
        (∀ x, P.span g' x ≤ P.span g x) ∧
        (∀ x, P.jetAt v x ∈ P.span g x) ∧
        ∀ x ∈ S, P.value a x ≠ 0 → P.jetAt v x ∉ P.span g' x

theorem jet_regrade {d e : ℕ} (h : d = e) (s : P.Form d) (x : X) :
    P.jet (h ▸ s : P.Form e) x = P.jet s x := by
  subst e
  rfl

/-- The projective avoidance recursion keeps the final degree in a prescribed
arithmetic progression. Each recursive step refines the progression to match
a positive power of its leading weight. -/
theorem exists_form_of_shortening (hp : p ≠ 0) (hshort : P.Shortening)
    (n : ℕ) (g : Fin n → P.WeightedForm) (S : Set X) (hS : IsClosed S)
    (hRank : P.RankBound S g) (b m : ℕ) (hm : 0 < m) :
    ∃ (j : ℕ) (s : P.Form (b + m * j)),
      (∀ x, P.jet s x ∈ P.span g x) ∧ ∀ x ∈ S, P.jet s x ≠ 0 := by
  induction n generalizing S b m with
  | zero =>
    have hspan (x : X) : P.span g x = ⊥ := by simp [span]
    have hfin (x : X) : Module.finrank (κ x) (P.span g x) = 0 := by
      rw [hspan]
      exact finrank_bot _ _
    have he : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := (hRank 0).eq_empty
      have hmem : x ∈ {y | y ∈ S ∧ Module.finrank (κ y) (P.span g y) = 0} := ⟨hx, hfin x⟩
      rw [hh] at hmem
      exact hmem
    exact ⟨0, P.formZero _, fun x => P.jet_formZero _ x ▸ (P.span g x).zero_mem,
      fun x hx => (he ▸ hx).elim⟩
  | succ n ih =>
    obtain ⟨k, a, v, g', hS', hRank', hspan, hv, hind⟩ := hshort n g S hS hRank m hm
    let e := m * k + 1
    let d := b + m * (v.1 + 1) - v.1
    have hle : v.1 + 1 ≤ b + m * (v.1 + 1) :=
      (Nat.le_mul_of_pos_left _ hm).trans (Nat.le_add_left _ _)
    have hd : 0 < d := by dsimp [d]; omega
    have hde : v.1 + d = b + m * (v.1 + 1) := by dsimp [d]; omega
    have he : 0 < e := by dsimp [e]; omega
    obtain ⟨j, s, hs, hne⟩ := ih g' (S ∩ {x | P.value a x = 0}) hS' hRank'
      (v.1 + e * d) (e * m) (Nat.mul_pos he hm)
    let q := d + m * j
    let j' := v.1 + 1 + k * q + j
    have hq : 0 < q := hd.trans_le (Nat.le_add_right _ _)
    have h₁ : v.1 + e * q = (v.1 + e * d) + (e * m) * j := by
      dsimp [q]
      ring
    have h₂ : v.1 + e * q = b + m * j' := by
      calc
        v.1 + e * q = (v.1 + d) + m * (k * q + j) := by
          dsimp [e, q]
          ring
        _ = b + m * j' := by rw [hde]; dsimp [j']; ring
    let w := P.weightPow a q
    let u : P.Form (v.1 + e * q) := P.formAdd (P.powSmul w v.2) (h₁.symm ▸ s)
    have hjet (x : X) : P.jet u x = (P.value a x ^ q) ^ p • P.jetAt v x + P.jet s x := by
      rw [show P.jet u x = P.jet (P.formAdd (P.powSmul w v.2) (h₁.symm ▸ s)) x from rfl,
        P.jet_formAdd, P.jet_powSmul, P.jet_regrade, P.value_weightPow]
      rfl
    refine ⟨j', h₂ ▸ u, ?_, ?_⟩
    · intro x
      rw [P.jet_regrade, hjet]
      exact (P.span g x).add_mem ((P.span g x).smul_mem _ (hv x)) (hspan x (hs x))
    · intro x hx
      rw [P.jet_regrade, hjet]
      by_cases hval : P.value a x = 0
      · have hz : ((P.value a x) ^ q) ^ p • P.jetAt v x = 0 := by
          rw [hval, zero_pow hq.ne', zero_pow hp, zero_smul]
        rw [hz, zero_add]
        exact hne x ⟨hx, hval⟩
      · intro hz
        have hscalar : ((P.value a x) ^ q) ^ p ≠ 0 := pow_ne_zero p (pow_ne_zero q hval)
        have hmul : ((P.value a x) ^ q) ^ p • P.jetAt v x ∈ P.span g' x := by
          rw [eq_neg_of_add_eq_zero_left hz]
          exact (P.span g' x).neg_mem (hs x)
        exact hind x hx hval ((P.span g' x).smul_mem_iff hscalar |>.mp hmul)

#print axioms exists_form_of_shortening

end PinchWeightedJets

end HartshorneC
