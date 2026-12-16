module

public import HartshorneC.IncidenceBertiniJacobian
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Localization

@[expose] public noncomputable section

namespace HartshorneC

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Each polynomial in the chart ideal is the dehomogenization of a homogeneous
form in the projective ideal. -/
theorem incidenceGeo_exists_dehomogeneousIdeal {k : Type} [Field k]
    {C : Scheme} (i : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    (j : Fin 4) (g : MvPolynomial (Fin 3) k) :
    sectionsChartEquiv k j g ∈ RingHom.ker (i.app (projectiveCoordinateChart k j).val).hom ↔
      ∃ (d : ℕ) (F : grading k (d • 1)),
        (F : Poly k) ∈ idealOfClosedSubscheme (grading k) i ∧
        dehomCoeff k j (F : Poly k) = g := by
  have h := mem_ker_app_basicOpen_iff (grading k) Nat.one_pos
    (MvPolynomial.X : Fin 4 → Poly k) (X_mem_degree_one k)
    (Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 3)
    (X_mem_degree_one k j) i (sectionsChartEquiv k j g)
  refine h.trans ?_
  constructor
  · rintro ⟨d, F, hF, he⟩
    refine ⟨d, F, hF, (sectionsChartEquiv k j).injective ?_⟩
    rwa [sectionsChartEquiv_dehomCoeff k j d _ F.property]
  · rintro ⟨d, F, hF, he⟩
    exact ⟨d, F, hF, by rw [← sectionsChartEquiv_dehomCoeff k j d _ F.property, he]⟩


/-- The nonpivot partial derivatives of a homogeneous lift realize the
partial derivatives of the prescribed affine equation at normalized points. -/
theorem incidenceGeo_exists_liftAffineGradient {k K : Type} [Field k] [Field K]
    (f : k →+* K) {C : Scheme} (i : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    (j : Fin 4) (g : MvPolynomial (Fin 3) k)
    (hg : sectionsChartEquiv k j g ∈ RingHom.ker (i.app (projectiveCoordinateChart k j).val).hom) :
    ∃ (d : ℕ) (F : grading k (d • 1)),
      (F : Poly k) ∈ idealOfClosedSubscheme (grading k) i ∧
      ∀ (v : Fin 3 → K) (l : Fin 3),
        eval₂ f (j.insertNth 1 v) (pderiv (j.succAbove l) (F : Poly k)) = eval₂ f v (pderiv l g) := by
  obtain ⟨d, F, hF, he⟩ := (incidenceGeo_exists_dehomogeneousIdeal i j g).mp hg
  refine ⟨d, F, hF, fun v l => ?_⟩
  rw [← eval₂_dehomCoeff, ← pderiv_dehomogenization, he]

end HartshorneC
