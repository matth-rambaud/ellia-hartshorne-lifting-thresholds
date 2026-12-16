module

public import HartshorneC.ConfigurationMap
public import HartshorneC.IncidenceBertiniSmooth
public import HartshorneC.LiftedPair
public import HartshorneC.SmoothDimension


/-! All-prime smooth surface construction in the polynomial model of projective space. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ProjectiveCohomology Stacks.ProjectiveChart

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} {k : Type} [Field k] {ι : ZMod p →+* k}

theorem nonempty_polynomialP1 (k : Type) [Field k] : Nonempty (polynomialP1 (.of k)) := by
  let e := Proj.basicOpenIsoSpec (lineGrading k) (MvPolynomial.X (0 : Fin 2))
    (X_mem_degree_one k (0 : Fin 2)) Nat.one_pos
  let : IsDomain (ChartRing k 1 0) := isDomain_chartRing (0 : Fin 2)
  let x : PrimeSpectrum (ChartRing k 1 0) := ⟨⊥, inferInstance⟩
  exact ⟨(e.inv x).val⟩

/-- The labelled lines are actual closed immersions in the indicated surface. -/
structure ArrangementSurface (D : Configuration ι) (q : grading k d) : Prop where
  nonzero : (q : Poly k) ≠ 0
  nonempty : Nonempty (projectiveHypersurface q)
  smooth : SmoothOfRelativeDimension 2 (surfaceMap q)
  contains : ∀ a (P : (D.lineByLabel a).UnitMinor),
    ∃ j : polynomialP1 (.of k) ⟶ projectiveHypersurface q,
      IsClosedImmersion j ∧ j ≫ projectiveHypersurfaceι q = P.embedding

variable {D : Configuration ι} {q : grading k d}

theorem ArrangementSurface.geometry (h : ArrangementSurface D q) :
    IsProper (surfaceMap q) ∧ IsCohenMacaulay (projectiveHypersurface q) ∧
    Equidimensional (projectiveHypersurface q) ∧ topologicalKrullDim (projectiveHypersurface q) = 2 := by
  have := h.nonempty
  have := h.smooth
  have := SmoothOfRelativeDimension.smooth 2 (surfaceMap q)
  exact ⟨inferInstance, smooth_over_field_CM (surfaceMap q),
    smooth_equidimensional 2 (surfaceMap q), by simpa using smooth_dimension 2 (surfaceMap q)⟩

theorem Configuration.exists_arrangement_surface [Infinite k] [Fintype (ZMod p)]
    (D : Configuration ι) (d : ℕ) (hd : Fintype.card (Configuration.LineLabel p) ≤ d) :
    ∃ (m : ℕ) (q : grading (GenericCoefficientField k (Fin m)) (d+1)),
      ArrangementSurface (D.baseExtend (algebraMap k (GenericCoefficientField k (Fin m)))) q := by
  obtain ⟨m, q, hq, hs, hlines⟩ := D.exists_smooth_projectiveHypersurface d hd
  let K := GenericCoefficientField k (Fin m)
  refine ⟨m, q, hq, ?_, hs, ?_⟩
  · obtain ⟨j, _⟩ := hlines (.inl none) (D.leftUnitMinor (algebraMap k K) none)
    exact (nonempty_polynomialP1 K).map j
  · intro a
    rw [D.baseExtend_line]
    intro P
    obtain ⟨j, hj⟩ := hlines a P
    have : IsClosedImmersion (j ≫ projectiveHypersurfaceι q) := by
      rw [hj]
      infer_instance
    exact ⟨j, IsClosedImmersion.of_comp j (projectiveHypersurfaceι q), hj⟩

/-- In every characteristic one may prescribe any lower bound on the degree. -/
theorem exists_arrangement_surface (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (_ : IsAlgClosed K)
      (ι : ZMod p →+* K) (D : Configuration ι) (d : ℕ) (q : grading K d),
      N ≤ d ∧ ArrangementSurface D q := by
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨D⟩ := exists_configuration (k := k) (p := p)
  let d := N + Fintype.card (Configuration.LineLabel p)
  obtain ⟨m, q, hq⟩ := D.exists_arrangement_surface d (by unfold d; omega)
  let K := GenericCoefficientField k (Fin m)
  have hc : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact ⟨K, inferInstance, hc, inferInstance, _, _, d+1, q, by unfold d; omega, hq⟩

end HartshorneC
