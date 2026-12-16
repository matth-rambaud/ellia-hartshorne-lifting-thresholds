module

public import HartshorneC.IncidenceBertiniSmooth
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public noncomputable section

namespace HartshorneC

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

variable {k : Type} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective Jacobian condition can be checked over an algebraic closure. -/
theorem projectiveJacobian_of_algebraicClosure (F : Poly k)
    (h : ∀ v : Fin 4 → AlgebraicClosure k, v ≠ 0 →
      ¬ vanishingGradient (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) F) v)
    {T : Type} [Field T] (f : k →+* T) {v : Fin 4 → T} (hv : v ≠ 0) :
    ¬ vanishingGradient (MvPolynomial.map f F) v := by
  let I := Ideal.span (insert F (Set.range (fun j : Fin 4 => pderiv j F)))
  have hr (j : Fin 4) : X j ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure k)]
    intro x hx
    have hx₀ : x = 0 := by
      by_contra hn
      apply h x hn
      constructor
      · simpa only [eval_map, aeval_def] using
          hx F (Ideal.subset_span (Set.mem_insert _ _))
      · intro l
        rw [pderiv_map, eval_map]
        exact hx (pderiv l F) (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self l)))
    simp [hx₀]
  intro hz
  have hI : I ≤ RingHom.ker (eval₂Hom f v) := by
    apply Ideal.span_le.mpr
    intro G hG
    change G ∈ insert F (Set.range (fun j : Fin 4 => pderiv j F)) at hG
    rcases hG with rfl | ⟨l, rfl⟩
    · change eval₂ f v _ = 0
      rw [← eval_map]
      exact hz.1
    · change eval₂ f v (pderiv l F) = 0
      rw [← eval_map, ← pderiv_map]
      exact hz.2 l
  apply hv
  funext j
  obtain ⟨n, hn⟩ := hr j
  have he := hI hn
  change eval₂Hom f v (X j ^ n) = 0 at he
  rw [map_pow, eval₂Hom_X'] at he
  exact by_contra (fun hj => pow_ne_zero n hj he)

/-- A form in the projective ideal with no geometric projective Jacobian
zeros defines a smooth surface containing the embedded scheme. -/
theorem smooth_surface_containing_of_algebraicClosureJacobian
    {C : Scheme} (i : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    {D : ℕ} (q : grading k D)
    (hq : (q : Poly k) ∈ idealOfClosedSubscheme (grading k) i)
    (hJac : ∀ v : Fin 4 → AlgebraicClosure k, v ≠ 0 →
      ¬ vanishingGradient (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (q : Poly k)) v) :
    SmoothOfRelativeDimension 2 (projectiveHypersurfaceι q ≫ projModelToSpec k 3) ∧
      ∃ j : C ⟶ projectiveHypersurface q, j ≫ projectiveHypersurfaceι q = i :=
  ⟨smoothOfRelativeDimension_projectiveHypersurface_of_gradient q
    (fun _ _ f _ hv => projectiveJacobian_of_algebraicClosure (q : Poly k) hJac f hv),
    exists_factor_through_projectiveHypersurface q i hq⟩

end HartshorneC
