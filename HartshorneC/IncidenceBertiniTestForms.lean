module

public import HartshorneC.IncidenceBertiniJets
public import HartshorneC.IncidenceEquationsPolynomial
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace HartshorneC

open scoped Matrix
open MvPolynomial

variable {k L α β : Type} [Field k] [Field L] [Algebra k L]
variable [Fintype α] {I : Ideal (Poly k)} {d : ℕ}

private theorem eval_pderiv_mul_X (v : Fin 4 → L) (A : Poly k) (r i : Fin 4) :
    aeval v (pderiv r (A * X i)) =
      aeval v (pderiv r A) * v i + if r = i then aeval v A else 0 := by
  by_cases h : r = i
  · subst i
    simp [mul_comm, add_comm]
  · have h' : i ≠ r := fun he => h he.symm
    simp [h, h', mul_comm]

/-- At a point off the base locus, linear multiples of one nonvanishing
form generate the value and the three affine first derivatives. -/
theorem jetMatrix_surjective_of_linear_multiples
    (B : Module.Basis α k (idealDegree I (d + 1))) (v : Fin 4 → L)
    (j : Fin 4) (hv : v j ≠ 0) {A : Poly k} (hA : A ∈ I)
    (hdeg : A.IsHomogeneous d) (hAv : aeval v A ≠ 0) :
    Function.Surjective (jetMatrix B v (fun r : Fin 4 => if r = j then none else some r)).mulVec := by
  let row : Fin 4 → Option (Fin 4) := fun r => if r = j then none else some r
  let q (i : Fin 4) : idealDegree I (d + 1) :=
    ⟨A * X i, hdeg.mul (isHomogeneous_X _ _), I.mul_mem_right _ hA⟩
  let T : Matrix (Fin 4) (Fin 4) L := Matrix.of fun r i => jetAt v (row r) (q i : Poly k)
  have kernel (z : Fin 4 → L) (hz : T *ᵥ z = 0) : z = 0 := by
    have hValue : aeval v A * (v ⬝ᵥ z) = 0 := by
      have h := congrFun hz j
      change (∑ i, jetAt v (row j) (A * X i) * z i) = 0 at h
      have hrow : row j = none := by simp [row]
      simp only [hrow, jetAt_none, map_mul, aeval_X, mul_assoc, ← Finset.mul_sum] at h
      exact h
    have hDot : v ⬝ᵥ z = 0 := (mul_eq_zero.mp hValue).resolve_left hAv
    have hOff (r : Fin 4) (hr : r ≠ j) : z r = 0 := by
      have h := congrFun hz r
      change (∑ i, jetAt v (row r) (A * X i) * z i) = 0 at h
      have hrow : row r = some r := by simp [row, hr]
      simp only [hrow, jetAt_some, eval_pderiv_mul_X] at h
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul] at h
      have hs : (∑ i, if r = i then aeval v A * z i else 0) = aeval v A * z r := by
        simp [eq_comm (a := r)]
      rw [hs] at h
      change aeval v (pderiv r A) * (v ⬝ᵥ z) + aeval v A * z r = 0 at h
      rw [hDot, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hAv
    have hAt : z j = 0 := by
      have hh : v ⬝ᵥ z = v j * z j := by
        unfold dotProduct
        rw [Finset.sum_eq_single j]
        · intro i _ hne
          rw [hOff i hne, mul_zero]
        · simp
      rw [hh] at hDot
      exact (mul_eq_zero.mp hDot).resolve_left hv
    funext r
    by_cases h : r = j
    · simpa [h] using hAt
    · exact hOff r h
  have hT : IsUnit T := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y heq
    apply sub_eq_zero.mp
    apply kernel
    rw [Matrix.mulVec_sub, heq, sub_self])
  exact jetMatrix_surjective_of_test_forms B v row q hT

/-- At a base point, multiplying vanishing linear forms by a nonzero
common factor preserves the rank of their selected first derivatives. -/
theorem jetMatrix_surjective_of_vanishing_linear_multiples [Fintype β] [DecidableEq β]
    (B : Module.Basis α k (idealDegree I (d + 1))) (v : Fin 4 → L)
    (idx : β → Fin 4) (A : Poly k) (g : β → Poly k)
    (hAg : ∀ i, A * g i ∈ I) (hAdeg : A.IsHomogeneous d) (hgdeg : ∀ i, (g i).IsHomogeneous 1)
    (hA : aeval v A ≠ 0) (hg : ∀ i, aeval v (g i) = 0)
    (hD : IsUnit (Matrix.of fun r i => aeval v (pderiv (idx r) (g i)))) :
    Function.Surjective (jetMatrix B v (some ∘ idx)).mulVec := by
  let q (i : β) : idealDegree I (d + 1) := ⟨A * g i, hAdeg.mul (hgdeg i), hAg i⟩
  let T : Matrix β β L := Matrix.of fun r i => jetAt v (some (idx r)) (q i : Poly k)
  let D : Matrix β β L := Matrix.of fun r i => aeval v (pderiv (idx r) (g i))
  have hT : T = aeval v A • D := by
    ext r i
    simp [T, D, q, hg]
  have hTUnit : IsUnit T := by
    apply (Matrix.isUnit_iff_isUnit_det T).mpr
    rw [hT, Matrix.det_smul]
    exact (hA.isUnit.pow _).mul ((Matrix.isUnit_iff_isUnit_det D).mp hD)
  exact jetMatrix_surjective_of_test_forms B v (some ∘ idx) q hTUnit

theorem pderiv_linearPolynomial (a : Fin 4 → k) (j : Fin 4) :
    pderiv j (linearPolynomial a) = C (a j) := by
  classical
  simp [linearPolynomial, pderiv_X, Pi.single_apply]

theorem pderiv_homogeneous_one (q : grading k 1) (j : Fin 4) :
    pderiv j (q : Poly k) = C (linearFormCoefficients q j) := by
  rw [← pderiv_linearPolynomial]
  congr 1
  apply MvPolynomial.ext
  intro m
  have hq : (q : Poly k).IsHomogeneous 1 := q.property
  by_cases hm : m.degree = 1
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp (by exact hm)
    simp [linearPolynomial, linearFormCoefficients, coeff_C_mul, coeff_X,
      Finsupp.single_left_inj one_ne_zero]
  · rw [hq.coeff_eq_zero hm, (linearPolynomial_homogeneous _).coeff_eq_zero hm]

end HartshorneC
