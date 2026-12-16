module

public import HartshorneC.IncidenceBertiniSurface
public import HartshorneC.PinchSurfaceGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial Stacks.ProjectiveChart

variable {k T : Type} [Field k] [Field T]

private theorem dehom_X_self (j : Fin 4) : dehomCoeff k j (X j) = 1 := by
  simp [dehomCoeff_eq_aeval]

private theorem dehom_X_succAbove (j : Fin 4) (i : Fin 3) :
    dehomCoeff k j (X (j.succAbove i)) = X i := by
  simp [dehomCoeff_eq_aeval]

/-- Chart derivatives are the dehomogenized derivatives in the
coordinates other than the chosen pivot. -/
theorem pderiv_dehomogenization (j : Fin 4) (i : Fin 3) (F : Poly k) :
    pderiv i (dehomCoeff k j F) = dehomCoeff k j (pderiv (j.succAbove i) F) := by
  classical
  have hX (r : Fin 4) :
      pderiv i (dehomCoeff k j (X r)) = dehomCoeff k j (pderiv (j.succAbove i) (X r)) := by
    rcases Fin.eq_self_or_eq_succAbove j r with hr | ⟨a, rfl⟩
    · have hne : j ≠ j.succAbove i := (Fin.succAbove_ne _ _).symm
      rw [hr, dehom_X_self, pderiv_one, pderiv_X_of_ne hne, map_zero]
    · by_cases h : a = i
      · subst a
        rw [dehom_X_succAbove, pderiv_X_self, pderiv_X_self, map_one]
      · rw [dehom_X_succAbove, pderiv_X_of_ne h,
          pderiv_X_of_ne (Fin.succAbove_right_injective.ne h), map_zero]
  induction F using MvPolynomial.induction_on with
  | C a => simp [dehomCoeff_eq_aeval]
  | add F G hF hG => simp [map_add, hF, hG]
  | mul_X F r hF => simp only [map_mul, pderiv_mul, map_add, hF, hX]

/-- Euler's identity also recovers the pivot derivative on the chart. -/
theorem dehomogenization_pivot_derivative (j : Fin 4) {d : ℕ} {F : Poly k}
    (hF : F.IsHomogeneous d) :
    dehomCoeff k j (pderiv j F) = d • dehomCoeff k j F -
      ∑ i : Fin 3, X i * pderiv i (dehomCoeff k j F) := by
  have h := congrArg (dehomCoeff k j) hF.sum_X_mul_pderiv
  rw [map_sum, map_nsmul, Fin.sum_univ_succAbove _ j] at h
  simp only [map_mul, dehom_X_self, one_mul, dehom_X_succAbove, ← pderiv_dehomogenization] at h
  exact eq_sub_of_add_eq h

/-- Evaluate a dehomogenized form at the affine chart coordinates, or
equivalently evaluate the original form with pivot coordinate one. -/
theorem eval₂_dehomCoeff (f : k →+* T) (j : Fin 4) (v : Fin 3 → T) (F : Poly k) :
    eval₂ f v (dehomCoeff k j F) = eval₂ f (j.insertNth 1 v) F := by
  have he : (eval₂Hom f v).comp (dehomCoeff k j) = eval₂Hom f (j.insertNth 1 v) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, coe_eval₂Hom, dehomCoeff_eq_aeval, aeval_C,
        MvPolynomial.algebraMap_eq, eval₂_C]
    · intro i
      obtain rfl | ⟨r, rfl⟩ := Fin.eq_self_or_eq_succAbove j i
      · simp [dehom_X_self]
      · simp [dehom_X_succAbove]
  exact DFunLike.congr_fun he F

/-- Each dehomogenized chart equation and its three derivatives generate
the unit ideal when no nonzero vector over any extension is a projective
Jacobian singularity. Testing the quotient field of a maximal ideal
avoids any restriction to closed points over the ground field. -/
theorem dehomogenized_jacobian_ideal_eq_top {F : Poly k} {d : ℕ}
    (hF : F.IsHomogeneous d)
    (hJac : ∀ (S : Type) [Field S] (f : k →+* S) (v : Fin 4 → S), v ≠ 0 →
      ¬ vanishingGradient (MvPolynomial.map f F) v) (j : Fin 4) :
    Ideal.span (insert (dehomCoeff k j F) (Set.range fun i : Fin 3 =>
      pderiv i (dehomCoeff k j F))) = ⊤ := by
  classical
  let G := dehomCoeff k j F
  let I := Ideal.span (insert G (Set.range fun i : Fin 3 => pderiv i G))
  change I = ⊤
  by_contra hProper
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hProper
  let _ : M.IsMaximal := hM
  let S := MvPolynomial (Fin 3) k ⧸ M
  let _ : Field S := Ideal.Quotient.field M
  let q : MvPolynomial (Fin 3) k →+* S := Ideal.Quotient.mk M
  let f : k →+* S := q.comp C
  let w : Fin 3 → S := fun i => q (X i)
  let v : Fin 4 → S := j.insertNth 1 w
  have hv : v ≠ 0 := by
    intro he
    have H := congrFun he j
    simp [v] at H
  have hEval : eval₂Hom f w = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f]
    · intro i
      simp [w]
  have zero_eval (P : MvPolynomial (Fin 3) k) (hP : P ∈ I) : eval₂ f w P = 0 := by
    change eval₂Hom f w P = 0
    rw [hEval]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hIM hP)
  apply hJac S f v hv
  constructor
  · rw [eval_map]
    change eval₂ f (j.insertNth 1 w) F = 0
    rw [← eval₂_dehomCoeff]
    exact zero_eval G (Ideal.subset_span (Set.mem_insert _ _))
  · intro l
    rw [pderiv_map, eval_map]
    change eval₂ f (j.insertNth 1 w) (pderiv l F) = 0
    rw [← eval₂_dehomCoeff]
    apply zero_eval
    have hG : G ∈ I := Ideal.subset_span (Set.mem_insert _ _)
    have hD (i : Fin 3) : pderiv i G ∈ I :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rcases Fin.eq_self_or_eq_succAbove j l with hl | ⟨i, rfl⟩
    · rw [hl, dehomogenization_pivot_derivative j hF]
      exact I.sub_mem (nsmul_mem hG d) (I.sum_mem fun i _ => I.mul_mem_left _ (hD i))
    · rw [← pderiv_dehomogenization]
      exact hD i

/-- The derivative classes generate the unit ideal in the affine chart
quotient by its hypersurface equation. -/
theorem quotient_derivatives_span_eq_top {G : MvPolynomial (Fin 3) k}
    (h : Ideal.span (insert G (Set.range fun i : Fin 3 => pderiv i G)) = ⊤) :
    Ideal.span (Set.range fun i : Fin 3 => Ideal.Quotient.mk (Ideal.span {G}) (pderiv i G)) = ⊤ := by
  let q := Ideal.Quotient.mk (Ideal.span {G})
  have hMap : Ideal.map q (Ideal.span (insert G (Set.range fun i : Fin 3 => pderiv i G))) ≤
      Ideal.span (Set.range fun i : Fin 3 => q (pderiv i G)) := by
    rw [Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    rcases Set.mem_insert_iff.mp hg with hg | hg
    · have hq : q G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [hg, hq]
      exact Ideal.zero_mem _
    · obtain ⟨i, rfl⟩ := hg
      exact Ideal.subset_span ⟨i, rfl⟩
  rw [h, Ideal.map_top] at hMap
  exact top_unique hMap

end HartshorneC
