module

public import HartshorneC.IncidencePrimeCurveTopology
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public noncomputable section

namespace HartshorneC

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X] {κ : X → Type} [∀ x, Field (κ x)]
variable {p : ℕ}

/-- Local evaluations and first jets for the \(p\)-multiple twists of a fixed
line bundle. Weights are sections of the untwisted powers of the ample
bundle. The displayed product rule uses the vanishing derivative of a
\(p\)-th power. -/
structure PrimeCurveJetSystem (p : ℕ) (X : Type) [TopologicalSpace X]
    (κ : X → Type) [∀ x, Field (κ x)] where
  Weight : ℕ → Type
  Form : ℕ → Type
  value : ∀ {d}, Weight d → (x : X) → κ x
  jet : ∀ {d}, Form d → (x : X) → Fin 3 → κ x
  weightPow : ∀ {d}, Weight d → (e : ℕ) → Weight (d * e)
  value_weightPow : ∀ {d} (h : Weight d) e x, value (weightPow h e) x = value h x ^ e
  formAdd : ∀ {d}, Form d → Form d → Form d
  jet_formAdd : ∀ {d} (s t : Form d) x, jet (formAdd s t) x = jet s x + jet t x
  powSmul : ∀ {d e}, Weight e → Form d → Form (d + e)
  jet_powSmul : ∀ {d e} (h : Weight e) (s : Form d) x,
    jet (powSmul h s) x = value h x ^ p • jet s x
  valueInterpolation : ∀ T : Finset X, (∀ x ∈ T, IsClosed ({x} : Set X)) →
    ∃ B, ∀ d ≥ B, ∀ c : (x : X) → κ x, ∃ h : Weight d,
      ∀ x ∈ T, value h x = c x
  jetInterpolation : ∀ T : Finset X, (∀ x ∈ T, IsClosed ({x} : Set X)) →
    ∃ B, ∀ d ≥ B, ∀ c : (x : X) → Fin 3 → κ x, ∃ h : Form d,
      ∀ x ∈ T, jet h x = c x
  vanishingWeight : ∀ D : Set X, IsClosed D → D ≠ univ →
    ∃ (d : ℕ) (h : Weight d), 0 < d ∧ (∀ x ∈ D, value h x = 0) ∧ ∃ x, value h x ≠ 0
  closedWeight : ∀ {d} (h : Weight d), IsClosed {x | value h x = 0}
  closedJet : ∀ {d} (s : Form d), IsClosed {x | jet s x = 0}
  closedPair : ∀ {d e} (s : Form d) (t : Form e),
    IsClosed {x | jet s x = 0 ∨ jet t x ∈ Submodule.span (κ x) {jet s x}}
  closedTriple : ∀ {d e f} (s : Form d) (t : Form e) (u : Form f),
    IsClosed {x | (jet s x = 0 ∨ jet t x ∈ Submodule.span (κ x) {jet s x}) ∨
      jet u x ∈ Submodule.span (κ x) {jet s x} ⊔ Submodule.span (κ x) {jet t x}}

namespace PrimeCurveJetSystem

variable (P : PrimeCurveJetSystem p X κ)

abbrev WeightedForm := Σ n, P.Form n

def jetAt (s : P.WeightedForm) (x : X) : Fin 3 → κ x := P.jet s.2 x

def zeroWeight {d : ℕ} (h : P.Weight d) : Set X := {x | P.value h x = 0}

def zeroJet (s : P.WeightedForm) : Set X := {x | P.jetAt s x = 0}

def initialBad : Option P.WeightedForm → Set X
  | none => ∅
  | some s => P.zeroJet s

def initialSpan (u : Option P.WeightedForm) (x : X) : Submodule (κ x) (Fin 3 → κ x) :=
  match u with
  | none => ⊥
  | some s => Submodule.span (κ x) {P.jetAt s x}

/-- Failure of independence of the new form with the optional input. -/
def badSingle (u : Option P.WeightedForm) (s : P.WeightedForm) : Set X :=
  {x | x ∈ P.initialBad u ∨ P.jetAt s x ∈ P.initialSpan u x}

/-- Failure of independence of two new forms modulo the optional input. -/
def badDouble (u : Option P.WeightedForm) (s t : P.WeightedForm) : Set X :=
  {x | x ∈ P.badSingle u s ∨
    P.jetAt t x ∈ P.initialSpan u x ⊔ Submodule.span (κ x) {P.jetAt s x}}

theorem isClosed_zeroWeight {d} (h : P.Weight d) : IsClosed (P.zeroWeight h) :=
  P.closedWeight h

theorem isClosed_zeroJet (s : P.WeightedForm) : IsClosed (P.zeroJet s) :=
  P.closedJet s.2

theorem isClosed_initialBad (u : Option P.WeightedForm) : IsClosed (P.initialBad u) := by
  cases u
  · exact isClosed_empty
  · exact P.isClosed_zeroJet _

theorem isClosed_badSingle (u : Option P.WeightedForm) (s : P.WeightedForm) :
    IsClosed (P.badSingle u s) := by
  cases u with
  | none => simpa [badSingle, initialBad, initialSpan, jetAt] using P.closedJet s.2
  | some u => exact P.closedPair u.2 s.2

theorem isClosed_badDouble (u : Option P.WeightedForm) (s t : P.WeightedForm) :
    IsClosed (P.badDouble u s t) := by
  cases u with
  | none => simpa [badDouble, badSingle, initialBad, initialSpan, jetAt] using P.closedPair s.2 t.2
  | some u => exact P.closedTriple u.2 s.2 t.2

theorem initialBad_subset_badSingle (u : Option P.WeightedForm) (s : P.WeightedForm) :
    P.initialBad u ⊆ P.badSingle u s := fun _ h => Or.inl h

theorem badSingle_subset_badDouble (u : Option P.WeightedForm) (s t : P.WeightedForm) :
    P.badSingle u s ⊆ P.badDouble u s t := fun _ h => Or.inl h

theorem zeroJet_some_eq_initialBad (s : P.WeightedForm) :
    P.initialBad (some s) = P.zeroJet s := rfl

def regradeForm {d e : ℕ} (h : d = e) (s : P.Form d) : P.Form e := h ▸ s

@[simp] theorem jet_regradeForm {d e : ℕ} (h : d = e) (s : P.Form d) (x : X) :
    P.jet (P.regradeForm h s) x = P.jet s x := by subst e; rfl

theorem exists_formInterpolating (T : Finset X) (hT : ∀ x ∈ T, IsClosed ({x} : Set X))
    (c : (x : X) → Fin 3 → κ x) :
    ∃ s : P.WeightedForm, ∀ x ∈ T, P.jetAt s x = c x := by
  obtain ⟨B, hB⟩ := P.jetInterpolation T hT
  obtain ⟨s, hs⟩ := hB B le_rfl c
  exact ⟨⟨B, s⟩, hs⟩

theorem exists_formMeeting (T : Finset X) (hT : ∀ x ∈ T, IsClosed ({x} : Set X))
    (R : (x : X) → (Fin 3 → κ x) → Prop) (hR : ∀ x ∈ T, ∃ v, R x v) :
    ∃ s : P.WeightedForm, ∀ x ∈ T, R x (P.jetAt s x) := by
  classical
  choose c hc using fun x : T => hR x x.property
  let c' (x : X) : Fin 3 → κ x := if hx : x ∈ T then c ⟨x, hx⟩ else 0
  obtain ⟨s, hs⟩ := P.exists_formInterpolating T hT c'
  refine ⟨s, fun x hx => ?_⟩
  rw [hs x hx]
  simpa only [c', dite_eq_left hx] using hc ⟨x, hx⟩

theorem eventually_weightMeeting (T : Finset X) (hT : ∀ x ∈ T, IsClosed ({x} : Set X)) :
    ∃ B, ∀ d ≥ B, ∀ R : (x : X) → κ x → Prop, (∀ x ∈ T, ∃ u, R x u) →
      ∃ h : P.Weight d, ∀ x ∈ T, R x (P.value h x) := by
  classical
  obtain ⟨B, hB⟩ := P.valueInterpolation T hT
  refine ⟨B, fun d hd R hR => ?_⟩
  choose c hc using fun x : T => hR x x.property
  let c' (x : X) : κ x := if hx : x ∈ T then c ⟨x, hx⟩ else 0
  obtain ⟨h, hh⟩ := hB d hd c'
  refine ⟨h, fun x hx => ?_⟩
  rw [hh x hx]
  simpa only [c', dite_eq_left hx] using hc ⟨x, hx⟩

omit [TopologicalSpace X] in
theorem finrank_span_jet_le (x : X) (v : Fin 3 → κ x) :
    Module.finrank (κ x) (Submodule.span (κ x) {v}) ≤ 1 := by
  by_cases hv : v = 0
  · subst v
    rw [Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le _
  · exact (finrank_span_singleton hv).le

theorem initialSpan_finrank_le (u : Option P.WeightedForm) (x : X) :
    Module.finrank (κ x) (P.initialSpan u x) ≤ 1 := by
  cases u with
  | none => exact (finrank_bot (κ x) (Fin 3 → κ x)).le.trans (Nat.zero_le _)
  | some s => exact finrank_span_jet_le x (P.jetAt s x)

theorem exists_jetOutside_two (u : Option P.WeightedForm) (x : X) (w : Fin 3 → κ x) :
    ∃ v : Fin 3 → κ x, v ∉ P.initialSpan u x ⊔ Submodule.span (κ x) {w} := by
  let A := P.initialSpan u x
  let B := Submodule.span (κ x) {w}
  have hrA := P.initialSpan_finrank_le u x
  have hrB : Module.finrank (κ x) B ≤ 1 := finrank_span_jet_le x w
  by_contra! h
  have htop : A ⊔ B = ⊤ := le_antisymm le_top (fun v _ => h v)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [htop, finrank_top] at hr
  simp only [Module.finrank_pi, Fintype.card_fin] at hr
  change Module.finrank (κ x) A ≤ 1 at hrA
  omega

theorem exists_jetOutside_one (u : Option P.WeightedForm) (x : X) :
    ∃ v : Fin 3 → κ x, v ∉ P.initialSpan u x := by
  obtain ⟨v, hv⟩ := P.exists_jetOutside_two u x 0
  exact ⟨v, fun h => hv ((show P.initialSpan u x ≤
    P.initialSpan u x ⊔ Submodule.span (κ x) {0} from le_sup_left) h)⟩

end PrimeCurveJetSystem

section Linear

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Adding a vector of a subspace to a nonzero multiple of an exterior
vector leaves the result outside the subspace. -/
theorem primeCurve_smul_add_notMem (W : Submodule F V) {v w : V} {a : F}
    (hv : v ∉ W) (hw : w ∈ W) (ha : a ≠ 0) : a • v + w ∉ W := by
  intro h
  apply hv
  have hr : a • v ∈ W := by simpa using W.sub_mem h hw
  have h := W.smul_mem a⁻¹ hr
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h

/-- A nonzero correction direction lets one avoid a subspace by choosing
one of two scalar values. -/
theorem exists_primeCurve_powCorrection (p : ℕ) (hp : p ≠ 0)
    (W : Submodule F V) (w v : V) (hv : v ∉ W) :
    ∃ b : F, w + b ^ p • v ∉ W := by
  by_cases hw : w ∈ W
  · refine ⟨1, ?_⟩
    simpa only [one_pow, add_comm, one_smul] using
      primeCurve_smul_add_notMem W hv hw (one_ne_zero : (1 : F) ≠ 0)
  · exact ⟨0, by simpa only [zero_pow hp, zero_smul, add_zero] using hw⟩

end Linear

end HartshorneC
