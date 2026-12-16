module

public import HartshorneC.IncidenceGeoSurface

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If the partial derivatives of a homogeneous form do not vanish
simultaneously at any projective prime, they do not vanish simultaneously
at a nonzero coordinate vector over any field extension. -/
theorem incidenceGeo_projectiveJacobian_of_primePoints {k K : Type} [Field k] [Field K]
    {d : ℕ} (F : grading k d)
    (h : ∀ x : ProjectiveSpectrum (grading k), ∃ j : Fin 4,
      pderiv j (F : Poly k) ∉ x.asHomogeneousIdeal.toIdeal)
    (f : k →+* K) (v : Fin 4 → K) (hv : v ≠ 0) :
    ¬ vanishingGradient (MvPolynomial.map f (F : Poly k)) v := by
  let I := RingHom.ker (eval₂Hom f v)
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have hx : ¬ HomogeneousIdeal.irrelevant (grading k) ≤ I.homogeneousCore (grading k) := by
    intro hi
    apply hv
    funext j
    have hX : X j ∈ HomogeneousIdeal.irrelevant (grading k) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (X_mem_degree_one k j)
    have hmem := Ideal.toIdeal_homogeneousCore_le (grading k) I (hi hX)
    change (eval₂Hom f v) (X j) = 0 at hmem
    rwa [eval₂Hom_X'] at hmem
  let x : ProjectiveSpectrum (grading k) :=
    ⟨I.homogeneousCore (grading k), hI.homogeneousCore, hx⟩
  obtain ⟨j, hj⟩ := h x
  intro hz
  have hmem : pderiv j (F : Poly k) ∈ I := by
    change eval₂ f v (pderiv j (F : Poly k)) = 0
    simpa only [pderiv_map, eval_map] using hz.2 j
  have hhom : (pderiv j (F : Poly k)).IsHomogeneous (d - 1) :=
    (show (F : Poly k).IsHomogeneous d from F.property).pderiv
  exact hj (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d - 1, hhom⟩ hmem)

/-- The projective prime criterion gives smoothness and containment in the
projective hypersurface API. -/
theorem incidenceGeo_smoothSurface_of_primeJacobian {k : Type} [Field k]
    {C : Scheme} (i : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    {d : ℕ} (F : grading k d)
    (hF : (F : Poly k) ∈ idealOfClosedSubscheme (grading k) i)
    (h : ∀ x : ProjectiveSpectrum (grading k), ∃ j : Fin 4,
      pderiv j (F : Poly k) ∉ x.asHomogeneousIdeal.toIdeal) :
    SmoothOfRelativeDimension 2 (projectiveHypersurfaceι F ≫ projModelToSpec k 3) ∧
      ∃ j : C ⟶ projectiveHypersurface F, j ≫ projectiveHypersurfaceι F = i :=
  smooth_surface_containing_of_algebraicClosureJacobian i F hF
    (incidenceGeo_projectiveJacobian_of_primePoints F h (algebraMap k (AlgebraicClosure k)))

end HartshorneC
