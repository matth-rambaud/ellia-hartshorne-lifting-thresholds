module

public import HartshorneC.IncidencePrimeSurfacePower
public import HartshorneC.IncidenceBertiniSmooth
public import HartshorneC.PinchSurfaceBaseChangeCharts

@[expose] public noncomputable section

namespace HartshorneC

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

variable {k K α : Type} [Field k] [Field K] [Fintype K] {p d : ℕ}
  [Fact p.Prime] [CharP k p] [CharP K p]

/-- The prime-field polynomial-vector method yields smooth projective
hypersurfaces whose base changes contain the given line embeddings. -/
theorem exists_primeForm_smooth_projectiveHypersurface_large
    (L : α → LineFrame K) (f : k →+* K)
    (H : Fin 4 → Poly k) (hH : ∀ j, (H j).IsHomogeneous d) (hd : 0 < d)
    (hL : ∀ a, (L a).primeFormCompatible p (fun j => MvPolynomial.map f (H j)))
    (hZ : ∀ v : Fin 4 → AlgebraicClosure k, v ≠ 0 → ∃ j, aeval v (H j) ≠ 0)
    (N : ℕ) :
    ∃ (D : ℕ) (q : grading k D),
      let qK := GradedRingHom.gradedAddHom (polyRed f) D q
      N ≤ D ∧ (q : Poly k) ≠ 0 ∧
      SmoothOfRelativeDimension 2 (projectiveHypersurfaceι q ≫ projModelToSpec k 3) ∧
      (∃ h : projectiveHypersurface qK ⟶ projectiveHypersurface q,
        IsPullback h (projectiveHypersurfaceι qK ≫ projModelToSpec K 3)
          (projectiveHypersurfaceι q ≫ projModelToSpec k 3) (Spec.map (CommRingCat.ofHom f))) ∧
      ∀ a (P : (L a).UnitMinor), ∃ j : polynomialP1 (.of K) ⟶ projectiveHypersurface qK,
        j ≫ projectiveHypersurfaceι qK = P.embedding := by
  obtain ⟨D, F, hND, hF₀, hF, hLines, hJac⟩ :=
    exists_primeForm_gradient_nonsingular_containing_forms_large L f H hH hd hL hZ N
  let q : grading k D := ⟨F, hF⟩
  let qK := GradedRingHom.gradedAddHom (polyRed f) D q
  refine ⟨D, q, hND, hF₀, smoothOfRelativeDimension_projectiveHypersurface_of_gradient q hJac,
    projectiveHypersurface_baseChange f q, ?_⟩
  intro a P
  exact exists_factor_through_projectiveHypersurface qK P.embedding
    (P.mem_projectiveIdeal_of_lineGradedMap_eq_zero qK (hLines a))

end HartshorneC
