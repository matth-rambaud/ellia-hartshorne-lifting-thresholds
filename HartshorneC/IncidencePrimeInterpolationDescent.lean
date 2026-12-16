module

public import HartshorneC.IncidencePrimeInterpolation
public import Mathlib.RingTheory.Trace.Basic

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial
open scoped Matrix

variable {k K α β γ : Type} [Field k] [Field K]

namespace LineFrame

theorem annihilatesForms_map (f : k →+* K) (L : LineFrame k)
    (c : Fin 4 → k) (G : Fin 4 → Poly k) (h : L.annihilatesForms c G) :
    (L.map f).annihilatesForms (f ∘ c) (fun j => MvPolynomial.map f (G j)) := by
  have hm := congrArg (MvPolynomial.map f) h
  simpa only [annihilatesForms, map_zero, map_sum, map_mul, MvPolynomial.map_C,
    ← lineGradedMap_map, Function.comp_apply] using hm

theorem annihilatesForms_sum {ι : Type} (L : LineFrame K) (c : Fin 4 → K)
    (s : Finset ι) (G : ι → Fin 4 → Poly K) (h : ∀ a ∈ s, L.annihilatesForms c (G a)) :
    L.annihilatesForms c (fun j => ∑ a ∈ s, G a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [annihilatesForms]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact L.annihilatesForms_add c _ _ (h a (Finset.mem_insert_self _ _))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

end LineFrame

section Galois

variable [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

private theorem exists_map_eq_of_galois_invariant (Q : Poly K)
    (h : ∀ σ : Gal(K/k), MvPolynomial.map σ.toRingHom Q = Q) :
    ∃ G : Poly k, MvPolynomial.map (algebraMap k K) G = Q := by
  classical
  apply mem_range_map_iff_coeffs_subset.mpr
  intro x hx
  obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.mp hx
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  change σ.toRingHom (Q.coeff m) = Q.coeff m
  have hm := congrArg (fun P : Poly K => P.coeff m) (h σ)
  simpa only [coeff_map] using hm

/-- Trace descends a homogeneous polynomial vector while preserving a chosen
coordinate's values on a Galois-stable list of points and preserving all
Galois-stable line constraints. -/
theorem descends_primeForms_interpolant (L : α → LineFrame K) (z : β → Fin 4 → K)
    (covector : α → γ → Fin 4 → K) (G : Fin 4 → Poly K)
    (i : Fin 4) (c : β → K) {D : ℕ}
    (hline : ∀ (σ : Gal(K/k)) a g, ∃ a' g', (L a').map σ.toRingHom = L a ∧
      σ.toRingHom ∘ covector a' g' = covector a g)
    (hpoint : ∀ (σ : Gal(K/k)) r, ∃ r', σ.toRingHom ∘ z r' = z r ∧ σ (c r') = c r)
    (hG : ∀ j, (G j).IsHomogeneous D)
    (hGline : ∀ a g, (L a).annihilatesForms (covector a g) G)
    (hGpoint : ∀ r, eval (z r) (G i) = c r) :
    ∃ H : Fin 4 → Poly k, (∀ j, (H j).IsHomogeneous D) ∧
      (∀ j, G j = 0 → H j = 0) ∧
      (∀ r, eval (z r) (MvPolynomial.map (algebraMap k K) (H i)) = c r) ∧
      ∀ a g, (L a).annihilatesForms (covector a g)
        (fun j => MvPolynomial.map (algebraMap k K) (H j)) := by
  classical
  obtain ⟨x, hx⟩ := Algebra.trace_surjective k K 1
  let Q (j : Fin 4) := ∑ σ : Gal(K/k), MvPolynomial.map σ.toRingHom (C x * G j)
  have hfix (j : Fin 4) (τ : Gal(K/k)) : MvPolynomial.map τ.toRingHom (Q j) = Q j := by
    simp only [Q, map_sum, map_map]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)
  choose H hH using fun j => exists_map_eq_of_galois_invariant (Q j) (hfix j)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro j
    have hQ : (Q j).IsHomogeneous D := IsHomogeneous.sum _ _ _
      (fun σ _ => ((hG j).C_mul x).map σ.toRingHom)
    rw [← hH j] at hQ
    intro m hm
    apply hQ
    rw [coeff_map]
    simpa only [map_zero] using (algebraMap k K).injective.ne hm
  · intro j hj
    apply (MvPolynomial.map_injective (algebraMap k K) (algebraMap k K).injective)
    simp [hH j, Q, hj]
  · intro r
    rw [hH i]
    have he (σ : Gal(K/k)) :
        eval (z r) (MvPolynomial.map σ.toRingHom (C x * G i)) = σ x * c r := by
      obtain ⟨r', hr, hc⟩ := hpoint σ r
      change σ.toRingHom (c r') = c r at hc
      change eval (z r) _ = σ.toRingHom x * c r
      rw [← hr, ← map_eval, map_mul, eval_C, hGpoint, map_mul, hc]
    simp only [Q, map_sum, he, ← Finset.sum_mul, ← trace_eq_sum_automorphisms, hx,
      map_one, one_mul]
  · intro a g
    simp only [hH, Q]
    apply (L a).annihilatesForms_sum _ _
    intro σ _
    obtain ⟨a', g', ha, hg⟩ := hline σ a g
    have h := (L a').annihilatesForms_map σ.toRingHom _ _
      ((L a').annihilatesForms_mul _ _ (hGline a' g') (C x))
    rwa [ha, hg] at h

/-- Homogeneous interpolation of a single coordinate over the base field.
The auxiliary vectors may lie in a finite Galois extension. -/
theorem exists_primeForms_interpolant_descended [Fintype α] [Fintype β]
    (L : α → LineFrame K) (z w : β → Fin 4 → K) (covector : α → γ → Fin 4 → K)
    (i : Fin 4) {D : ℕ} (hD : Fintype.card α + Fintype.card β ≤ D)
    (hz : ∀ r, z r ≠ 0)
    (hs : ∀ r s, r ≠ s → z r ∉ Submodule.span K {z s})
    (hw : ∀ a r g, z r ∈ (L a).frameSpan → covector a g ⬝ᵥ w r = 0)
    (hline : ∀ (σ : Gal(K/k)) a g, ∃ a' g', (L a').map σ.toRingHom = L a ∧
      σ.toRingHom ∘ covector a' g' = covector a g)
    (hpoint : ∀ (σ : Gal(K/k)) r, ∃ r', σ.toRingHom ∘ z r' = z r ∧ σ (w r' i) = w r i) :
    ∃ H : Fin 4 → Poly k, (∀ j, (H j).IsHomogeneous D) ∧
      (∀ j, (∀ r, w r j = 0) → H j = 0) ∧
      (∀ r, eval (z r) (MvPolynomial.map (algebraMap k K) (H i)) = w r i) ∧
      ∀ a g, (L a).annihilatesForms (covector a g)
        (fun j => MvPolynomial.map (algebraMap k K) (H j)) := by
  obtain ⟨G, hG, hGpoint, hGzero, hGline⟩ := exists_primeForms_interpolant
    L z w covector hz hs hw hD
  obtain ⟨H, hH, hH₀, hHpoint, hHline⟩ := descends_primeForms_interpolant
    L z covector G i (fun r => w r i) hline hpoint hG hGline (fun r => hGpoint r i)
  exact ⟨H, hH, fun j hj => hH₀ j (hGzero j hj), hHpoint, hHline⟩

end Galois

end HartshorneC
