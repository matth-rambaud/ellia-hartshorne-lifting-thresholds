module

public import HartshorneC.IncidencePrimeSurface
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial

variable {k K E : Type} [Field k] [Field K] [Field E]

/-- Absence of common projective zeros over an algebraically closed extension
implies absence of common projective zeros over every field extension. -/
theorem forms_noCommonProjectiveZero_baseChange [Algebra k E] [IsAlgClosed E]
    (H : Fin 4 → Poly k)
    (h : ∀ v : Fin 4 → E, v ≠ 0 → ∃ j, aeval v (H j) ≠ 0)
    (g : k →+* K) (v : Fin 4 → K) (hv : v ≠ 0) :
    ∃ j, eval v (MvPolynomial.map g (H j)) ≠ 0 := by
  let I := Ideal.span (Set.range H)
  have hr (j : Fin 4) : X j ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := E)]
    intro x hx
    have hx0 : x = 0 := by
      by_contra hn
      obtain ⟨i, hi⟩ := h x hn
      exact hi (hx (H i) (Ideal.subset_span (Set.mem_range_self i)))
    simp [hx0]
  by_contra! hz
  have hI : I ≤ RingHom.ker (eval₂Hom g v) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change eval₂ g v (H i) = 0
    simpa only [eval_map] using hz i
  apply hv
  funext j
  obtain ⟨n, hn⟩ := hr j
  have he := hI hn
  change eval₂Hom g v (X j ^ n) = 0 at he
  rw [map_pow, eval₂Hom_X'] at he
  exact by_contra (fun hj => pow_ne_zero n hj he)

variable {p d : ℕ} [Fact p.Prime] [CharP k p] [CharP K p]

/-- The containing-form construction requires a zero-set calculation only
over an algebraic closure of the coefficient field. -/
theorem exists_primeForm_gradient_nonsingular_containing_forms_of_algebraicClosure
    {α : Type} (L : α → LineFrame K) (f : k →+* K)
    (H : Fin 4 → Poly k) (hH : ∀ j, (H j).IsHomogeneous d)
    (hL : ∀ a, (L a).primeFormCompatible p (fun j => MvPolynomial.map f (H j)))
    (hZ : ∀ v : Fin 4 → AlgebraicClosure k, v ≠ 0 → ∃ j, aeval v (H j) ≠ 0) :
    ∃ F : Poly k, F ≠ 0 ∧ F.IsHomogeneous (d * p + 1) ∧
      (∀ a, MvPolynomial.map f F ∈ (L a).homogeneousIdeal) ∧
      ∀ (T : Type) [Field T] (g : k →+* T) (v : Fin 4 → T),
        v ≠ 0 → ¬ vanishingGradient (MvPolynomial.map g F) v := by
  apply exists_primeForm_gradient_nonsingular_containing_forms L f H hH hL
  intro T _ g v hv
  exact forms_noCommonProjectiveZero_baseChange H hZ g v hv

end HartshorneC
