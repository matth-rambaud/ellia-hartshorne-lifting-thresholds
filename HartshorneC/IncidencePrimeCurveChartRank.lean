module

public import HartshorneC.IncidencePrimeCurveAtlas

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing
open HartshorneC.Full

namespace HartshorneC.PrimeCurveTwist

variable {X Y : Scheme} {H M : X.Modules}
variable [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]

/-- Local coordinates on relative first jets. The coordinate of a regular
function is obtained by evaluating three regular functions on the same open. -/
structure JetCoordinates (f : X ⟶ Y) (U : X.Opens) where
  atPoint : (x : U) → RelativeJetTarget f x.val ≃ₗ[ResidueField (X.presheaf.stalk x.val)]
    (Fin 3 → ResidueField (X.presheaf.stalk x.val))
  equation : Γ(X, U) → Fin 3 → Γ(X, U)
  equation_eval : ∀ (a : Γ(X, U)) (x : U),
    atPoint x (relativeJet f x.val ((X.presheaf.germ U x.val x.property).hom a)) =
      fun i => PrimeCurveRank.evaluate x (equation a i)

abbrev HasJetCoordinates (f : X ⟶ Y) :=
  ∀ (W : X.Opens) (x : X), x ∈ W →
    ∃ (U : X.Opens), x ∈ U ∧ U ≤ W ∧ Nonempty (JetCoordinates f U)

namespace JetChart

/-- Restrict both frames to an open. -/
def res (C : JetChart M H) {V : X.Opens} (h : V ≤ C.openSet) : JetChart M H :=
  ⟨V, C.fixed.res (homOfLE h), C.ample.res (homOfLE h)⟩

omit [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H] in
theorem jet_res (C : JetChart M H) (f : X ⟶ Y) {V : X.Opens} (h : V ≤ C.openSet)
    (x : V) {d : ℕ} (s : Γ(FormModule H M d, ⊤)) :
    (C.res h).jet f x s = C.jet f ⟨x.val, h x.property⟩ s := by
  unfold jet res
  congr 1
  rw [← Frame.formEquation_res]
  exact X.presheaf.germ_res_apply (homOfLE h) x.val x.property _

/-- First jets at an arbitrary point, with compatible frames in all degrees. -/
def rawJet (f : X ⟶ Y) {d : ℕ} (s : Γ(FormModule H M d, ⊤)) (x : X) :
    RelativeJetTarget f x :=
  let C := JetChart.choose (M := M) (H := H) x
  C.val.jet f ⟨x, C.property⟩ s

def chosenValue {d : ℕ} (s : Γ(WeightModule H d, ⊤)) (x : X) : ResidueField (X.presheaf.stalk x) :=
  let C := JetChart.choose (M := M) (H := H) x
  C.val.value ⟨x, C.property⟩ s

theorem chosenValue_ne_zero_iff_nonvanishing {d : ℕ} (s : Γ(WeightModule H d, ⊤)) (x : X) :
    chosenValue (M := M) s x ≠ 0 ↔
      x ∈ Stacks.Ample.nonvanishingLocus (WeightModule H d) s :=
  (JetChart.choose (M := M) (H := H) x).val.value_ne_zero_iff_nonvanishing _ s

omit [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H] in
/-- In degrees divisible by the characteristic a change of frames induces
a common linear transformation and a nonzero rescaling in each degree. -/
theorem exists_jet_transition (p : ℕ) (f : X ⟶ Y) (C D : JetChart M H) {x : X}
    [CharP (X.presheaf.stalk x) p] (hx : x ∈ C.openSet) (hy : x ∈ D.openSet) :
    ∃ (T : RelativeJetTarget f x →ₗ[ResidueField (X.presheaf.stalk x)] RelativeJetTarget f x)
      (c : ℕ → ResidueField (X.presheaf.stalk x)), Function.Injective T ∧ (∀ d, c d ≠ 0) ∧
      ∀ {d : ℕ} (s : Γ(FormModule H M (d * p), ⊤)),
        C.jet f ⟨x, hx⟩ s = c d • T (D.jet f ⟨x, hy⟩ s) := by
  let A := X.presheaf.stalk x
  let B := Y.presheaf.stalk (f x)
  let _ : Algebra B A := (f.stalkMap x).hom.toAlgebra
  obtain ⟨u, v, hu, hv, he⟩ := C.exists_equation_transition D hx hy
  refine ⟨PrimeCurveLocalJet.jetMul B A u, fun d => residue A (v ^ d) ^ p,
    PrimeCurveLocalJet.jetMul_injective_of_isUnit B A hu,
    fun d => pow_ne_zero p (((hv.pow d).map (residue A)).ne_zero), fun {d} s => ?_⟩
  unfold jet
  rw [he, pow_mul]
  exact PrimeCurveLocalJet.jet_mul_pow_mul B A p d u v _

end JetChart

namespace JetCoordinates

variable {f : X ⟶ Y} {p : ℕ}

/-- A fixed linear identification for the abstract finite-field algorithm. -/
def chooseAt (h : HasJetCoordinates f) (x : X) :
    RelativeJetTarget f x ≃ₗ[ResidueField (X.presheaf.stalk x)] (Fin 3 → ResidueField (X.presheaf.stalk x)) :=
  let e := h ⊤ x trivial
  e.choose_spec.2.2.some.atPoint ⟨x, e.choose_spec.1⟩

def jetAt (h : HasJetCoordinates f) {d : ℕ} (s : Γ(FormModule H M (d * p), ⊤)) (x : X) :
    Fin 3 → ResidueField (X.presheaf.stalk x) :=
  chooseAt h x (JetChart.rawJet f s x)

theorem comparison (h : HasJetCoordinates f) (C : JetChart M H)
    (E : JetCoordinates f C.openSet) (x : C.openSet) [CharP (X.presheaf.stalk x.val) p] :
    ∃ (T : (Fin 3 → ResidueField (X.presheaf.stalk x.val)) →ₗ[ResidueField (X.presheaf.stalk x.val)] Fin 3 → ResidueField (X.presheaf.stalk x.val))
      (c : ℕ → ResidueField (X.presheaf.stalk x.val)), Function.Injective T ∧ (∀ d, c d ≠ 0) ∧
      ∀ {d : ℕ} (s : Γ(FormModule H M (d * p), ⊤)),
        jetAt (p := p) h s x.val =
          c d • T (fun i => PrimeCurveRank.evaluate x (E.equation (C.fixed.formEquation C.ample s) i)) := by
  let D := JetChart.choose (M := M) (H := H) x.val
  obtain ⟨S, c, hS, hc, he⟩ := D.val.exists_jet_transition p f C D.property x.property
  let T := ((chooseAt h x.val).toLinearMap.comp S).comp (E.atPoint x).symm.toLinearMap
  refine ⟨T, c, (chooseAt h x.val).injective.comp (hS.comp (E.atPoint x).symm.injective), hc,
    fun {d} s => ?_⟩
  have hg := E.equation_eval (C.fixed.formEquation C.ample s) x
  change E.atPoint x (C.jet f x s) = _ at hg
  change chooseAt h x.val (D.val.jet f ⟨x.val, D.property⟩ s) =
    c d • chooseAt h x.val (S ((E.atPoint x).symm
      (fun i => PrimeCurveRank.evaluate x (E.equation (C.fixed.formEquation C.ample s) i))))
  rw [he, map_smul, ← hg, LinearEquiv.symm_apply_apply]

abbrev WeightedForm (H M : X.Modules) (p : ℕ) := Σ d : ℕ, Γ(FormModule H M (d * p), ⊤)

theorem exists_equations (h : HasJetCoordinates f)
    (hchar : ∀ x : X, CharP (X.presheaf.stalk x) p) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧
      ∃ a : WeightedForm H M p → Fin 3 → Γ(X, U), ∀ y : U,
        (∀ s, jetAt (p := p) h s.2 y.val = 0 ↔
          ∀ i, PrimeCurveRank.evaluate y (a s i) = 0) ∧
        (∀ s t, PrimeCurveRank.badPair (K := ResidueField (X.presheaf.stalk y.val))
            (jetAt (p := p) h s.2 y.val) (jetAt (p := p) h t.2 y.val) ↔
          ∀ i j, PrimeCurveRank.evaluate y (a s i * a t j - a s j * a t i) = 0) ∧
        (∀ s t u, PrimeCurveRank.badTriple (K := ResidueField (X.presheaf.stalk y.val))
            (jetAt (p := p) h s.2 y.val) (jetAt (p := p) h t.2 y.val) (jetAt (p := p) h u.2 y.val) ↔
          PrimeCurveRank.evaluate y (Matrix.of ![a s, a t, a u]).det = 0) := by
  let C := JetChart.choose (M := M) (H := H) x
  obtain ⟨U, hx, hU, ⟨E⟩⟩ := h C.val.openSet x C.property
  let D := C.val.res hU
  let a (s : WeightedForm H M p) := E.equation (D.fixed.formEquation D.ample s.2)
  refine ⟨U, hx, a, fun y => ?_⟩
  let _ := hchar y.val
  obtain ⟨T, c, hT, hc, he⟩ := comparison (p := p) h D E y
  have hg (s : WeightedForm H M p) :
      jetAt (p := p) h s.2 y.val =
        c s.1 • T (fun i => PrimeCurveRank.evaluate y (a s i)) := he s.2
  refine ⟨fun s => ?_, fun s t => ?_, fun s t u => ?_⟩
  · rw [hg, smul_eq_zero, or_iff_right (hc _), ← map_zero T]
    exact hT.eq_iff.trans funext_iff
  · rw [hg s, hg t]
    refine (PrimeCurveRank.badPair_scaled_map_iff
      (fun i => PrimeCurveRank.evaluate y (a s i)) (fun i => PrimeCurveRank.evaluate y (a t i))
      T hT (hc s.1) (hc t.1)).trans ?_
    rw [PrimeCurveRank.badPair_iff_minors]
    simp only [map_sub, map_mul]
  · rw [hg s, hg t, hg u]
    refine (PrimeCurveRank.badTriple_scaled_map_iff (fun i => PrimeCurveRank.evaluate y (a s i))
      (fun i => PrimeCurveRank.evaluate y (a t i)) (fun i => PrimeCurveRank.evaluate y (a u i))
      T hT (hc s.1) (hc t.1) (hc u.1)).trans ?_
    rw [RingHom.map_det]
    have hmat : (PrimeCurveRank.evaluate y).mapMatrix (Matrix.of ![a s, a t, a u]) =
        Matrix.of ![fun i => PrimeCurveRank.evaluate y (a s i),
          fun i => PrimeCurveRank.evaluate y (a t i),
          fun i => PrimeCurveRank.evaluate y (a u i)] := by
      ext i j
      fin_cases i <;> rfl
    rw [hmat]
    exact PrimeCurveRank.badTriple_iff_det (Matrix.of ![
      fun i => PrimeCurveRank.evaluate y (a s i),
      fun i => PrimeCurveRank.evaluate y (a t i),
      fun i => PrimeCurveRank.evaluate y (a u i)])

theorem isClosed_jetZero (h : HasJetCoordinates f)
    (hchar : ∀ x : X, CharP (X.presheaf.stalk x) p) {d : ℕ} (s : Γ(FormModule H M (d * p), ⊤)) :
    IsClosed {x | jetAt (p := p) h s x = 0} := by
  refine PrimeCurveRank.isClosed_of_local_equations _ fun x hx => ?_
  obtain ⟨U, hU, a, ha⟩ := exists_equations (M := M) (H := H) h hchar x
  have hne := mt ((ha ⟨x, hU⟩).1 ⟨d, s⟩).mpr hx
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  exact ⟨U, hU, a ⟨d, s⟩ i, hi, fun y hy => ((ha y).1 ⟨d, s⟩).mp hy i⟩

theorem isClosed_jetBadPair (h : HasJetCoordinates f)
    (hchar : ∀ x : X, CharP (X.presheaf.stalk x) p) {d e : ℕ}
    (s : Γ(FormModule H M (d * p), ⊤)) (t : Γ(FormModule H M (e * p), ⊤)) :
    IsClosed {x | PrimeCurveRank.badPair (K := ResidueField (X.presheaf.stalk x))
      (jetAt (p := p) h s x) (jetAt (p := p) h t x)} := by
  refine PrimeCurveRank.isClosed_of_local_equations _ fun x hx => ?_
  obtain ⟨U, hU, a, ha⟩ := exists_equations (M := M) (H := H) h hchar x
  have hne := mt ((ha ⟨x, hU⟩).2.1 ⟨d, s⟩ ⟨e, t⟩).mpr hx
  push Not at hne
  obtain ⟨i, j, hne⟩ := hne
  exact ⟨U, hU, _, hne, fun y hy => ((ha y).2.1 ⟨d, s⟩ ⟨e, t⟩).mp hy i j⟩

theorem isClosed_jetBadTriple (h : HasJetCoordinates f)
    (hchar : ∀ x : X, CharP (X.presheaf.stalk x) p) {d e g : ℕ}
    (s : Γ(FormModule H M (d * p), ⊤)) (t : Γ(FormModule H M (e * p), ⊤))
    (u : Γ(FormModule H M (g * p), ⊤)) :
    IsClosed {x | PrimeCurveRank.badTriple (K := ResidueField (X.presheaf.stalk x))
      (jetAt (p := p) h s x) (jetAt (p := p) h t x) (jetAt (p := p) h u x)} := by
  refine PrimeCurveRank.isClosed_of_local_equations _ fun x hx => ?_
  obtain ⟨U, hU, a, ha⟩ := exists_equations (M := M) (H := H) h hchar x
  exact ⟨U, hU, _, mt ((ha ⟨x, hU⟩).2.2 ⟨d, s⟩ ⟨e, t⟩ ⟨g, u⟩).mpr hx,
    fun y hy => ((ha y).2.2 ⟨d, s⟩ ⟨e, t⟩ ⟨g, u⟩).mp hy⟩

end JetCoordinates

end HartshorneC.PrimeCurveTwist
