module

public import HartshorneC.IncidenceInterpolationConfiguration
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace HartshorneC

open scoped Matrix
open MvPolynomial
open LineFrame

variable {K : Type} [Field K]

private theorem eval_aeval_four (v : Fin 4 → K) (f : Fin 4 → Poly K) (q : Poly K) :
    eval v (aeval f q) = eval (fun i => eval v (f i)) q := by
  change eval v (eval₂ C f q) = _
  rw [eval_eval₂]
  have hC : (eval v).comp (C : K →+* Poly K) = RingHom.id K := by
    ext a
    simp
  rw [hC, eval₂_id]

section Infinite

variable [Infinite K]

/-- Over an infinite field, the kernel of line substitution is exactly the
ideal of polynomials vanishing on all vectors in the line span. -/
theorem LineFrame.mem_homogeneousIdeal_iff (L : LineFrame K) (q : Poly K) :
    q ∈ L.homogeneousIdeal ↔ ∀ v ∈ L.frameSpan, eval v q = 0 := by
  constructor
  · intro h v hv
    exact L.homogeneousIdeal_le_eval_ker hv h
  · intro h
    change L.lineGradedMap q = 0
    apply MvPolynomial.funext
    intro v
    have hv : ![v 0, v 1] = v := by
      funext i
      fin_cases i <;> rfl
    rw [← hv, L.eval_lineGradedMap, map_zero]
    exact h _ ((L.mem_frameSpan_iff _).mpr ⟨v 0, v 1, rfl⟩)

private theorem homogeneousIdeal_coordinateSpan (L : LineFrame K) (s : Set (Fin 4))
    [DecidablePred (· ∈ s)]
    (hSpan : ∀ v, v ∈ L.frameSpan ↔ ∀ i ∈ s, v i = 0) :
    L.homogeneousIdeal = Ideal.span (X '' s : Set (Poly K)) := by
  rw [span_X_image_eq_ker_aeval_ite_mem]
  ext q
  rw [L.mem_homogeneousIdeal_iff]
  change (∀ v ∈ L.frameSpan, eval v q = 0) ↔
    aeval (fun x => if x ∈ sᶜ then X (R := K) x else 0) q = 0
  constructor
  · intro h
    apply MvPolynomial.funext
    intro w
    rw [eval_aeval_four, map_zero]
    apply h _ ((hSpan _).mpr ?_)
    intro i hi
    simp [hi]
  · intro h v hv
    have H := congrArg (eval v) h
    rw [eval_aeval_four, map_zero] at H
    have hv' : (fun i => eval v (if i ∈ sᶜ then X (R := K) i else 0)) = v := by
      funext i
      by_cases hi : i ∈ s
      · simp [hi, (hSpan v).mp hv i hi]
      · simp [hi]
    rwa [hv'] at H

omit [Infinite K] in
private theorem axisU_frameSpan_zero (v : Fin 4 → K) :
    v ∈ (axisU (R := K)).frameSpan ↔ v 2 = 0 ∧ v 3 = 0 := by
  rw [mem_frameSpan_iff]
  constructor
  · rintro ⟨s, t, rfl⟩
    simp [axisU, atCoords]
  · rintro ⟨h₂, h₃⟩
    refine ⟨v 0, v 1, ?_⟩
    funext j
    fin_cases j <;> simp [axisU, atCoords, h₂, h₃]

omit [Infinite K] in
private theorem star_frameSpan_zero (v : Fin 4 → K) :
    v ∈ (LineFrame.star (R := K)).frameSpan ↔ v 1 = 0 ∧ v 3 = 0 := by
  rw [mem_frameSpan_iff]
  constructor
  · rintro ⟨s, t, rfl⟩
    simp [LineFrame.star, atCoords]
  · rintro ⟨h₁, h₃⟩
    refine ⟨v 0, v 2, ?_⟩
    funext j
    fin_cases j <;> simp [LineFrame.star, atCoords, h₁, h₃]

/-- The reduced union of the two coordinate lines through the first basis
point has the plane generator and the product generator. -/
theorem coordinate_pair_ideal :
    (axisU (R := K)).homogeneousIdeal ⊓ (LineFrame.star (R := K)).homogeneousIdeal =
      Ideal.span ({X 3, X 1 * X 2} : Set (Poly K)) := by
  classical
  have hU : (axisU (R := K)).homogeneousIdeal = Ideal.span (X '' ({2, 3} : Set (Fin 4))) := by
    apply homogeneousIdeal_coordinateSpan
    intro v
    rw [axisU_frameSpan_zero]
    simp
  have hV : (LineFrame.star (R := K)).homogeneousIdeal = Ideal.span (X '' ({1, 3} : Set (Fin 4))) := by
    apply homogeneousIdeal_coordinateSpan
    intro v
    rw [star_frameSpan_zero]
    simp
  rw [hU, hV]
  let e (i : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single i 1
  have hGen : Ideal.span ({X 3, X 1 * X 2} : Set (Poly K)) =
      Ideal.span ((fun v : Fin 4 →₀ ℕ => monomial v (1 : K)) '' {e 3, e 1 + e 2}) := by
    congr 1
    simp [Set.image_insert_eq, e, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  apply le_antisymm
  · intro q hq
    rw [hGen]
    apply mem_ideal_span_monomial_image.mpr
    intro v hv
    obtain ⟨i, hi, hvi⟩ := (mem_ideal_span_X_image.mp hq.1) v hv
    obtain ⟨j, hj, hvj⟩ := (mem_ideal_span_X_image.mp hq.2) v hv
    by_cases h3 : v 3 = 0
    · have h2 : v 2 ≠ 0 := by
        rcases Set.mem_insert_iff.mp hi with rfl | hi
        · exact hvi
        · exact (hvi ((Set.mem_singleton_iff.mp hi).symm ▸ h3)).elim
      have h1 : v 1 ≠ 0 := by
        rcases Set.mem_insert_iff.mp hj with rfl | hj
        · exact hvj
        · exact (hvj ((Set.mem_singleton_iff.mp hj).symm ▸ h3)).elim
      refine ⟨e 1 + e 2, by simp, ?_⟩
      intro k
      fin_cases k <;> simp [e, Nat.one_le_iff_ne_zero, h1, h2]
    · refine ⟨e 3, by simp, ?_⟩
      intro k
      fin_cases k <;> simp [e, Nat.one_le_iff_ne_zero, h3]
  · apply Ideal.span_le.mpr
    intro q hq
    have hU₂ : (X 2 : Poly K) ∈ Ideal.span (X '' ({2, 3} : Set (Fin 4))) :=
      Ideal.subset_span ⟨2, by simp, rfl⟩
    have hV₁ : (X 1 : Poly K) ∈ Ideal.span (X '' ({1, 3} : Set (Fin 4))) :=
      Ideal.subset_span ⟨1, by simp, rfl⟩
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨Ideal.subset_span ⟨3, by simp, rfl⟩, Ideal.subset_span ⟨3, by simp, rfl⟩⟩
    · obtain rfl := Set.mem_singleton_iff.mp hq
      exact ⟨Ideal.mul_mem_left _ _ hU₂, Ideal.mul_mem_right _ _ hV₁⟩

end Infinite

/-- Substitution by the rows of an ambient coordinate matrix. -/
def linearSubstitution (M : Matrix (Fin 4) (Fin 4) K) : Poly K →ₐ[K] Poly K :=
  aeval (fun j => linearPolynomial (M j))

theorem eval_linearSubstitution (M : Matrix (Fin 4) (Fin 4) K) (q : Poly K) (v : Fin 4 → K) :
    eval v (linearSubstitution M q) = eval (M *ᵥ v) q := by
  rw [linearSubstitution, eval_aeval_four]
  simp only [eval_linearPolynomial]
  rfl

@[simp] theorem linearSubstitution_X (M : Matrix (Fin 4) (Fin 4) K) (i : Fin 4) :
    linearSubstitution M (X i) = linearPolynomial (M i) := aeval_X _ _

section Infinite

variable [Infinite K]

omit [Infinite K] in
private theorem transform_frameSpan_iff (M : Matrix (Fin 4) (Fin 4) K)
    (L : LineFrame K) (v : Fin 4 → K) :
    v ∈ (L.transform M).frameSpan ↔ ∃ z ∈ L.frameSpan, M *ᵥ z = v := by
  change (∃ x, (L.transform M).matrix *ᵥ x = v) ↔
    ∃ z, (∃ x, L.matrix *ᵥ x = z) ∧ M *ᵥ z = v
  simp only [matrix_transform, ← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨_, ⟨x, rfl⟩, h⟩
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    exact ⟨x, h⟩

theorem mem_transform_homogeneousIdeal_iff (M : Matrix (Fin 4) (Fin 4) K)
    (L : LineFrame K) (q : Poly K) :
    q ∈ (L.transform M).homogeneousIdeal ↔ linearSubstitution M q ∈ L.homogeneousIdeal := by
  rw [mem_homogeneousIdeal_iff, mem_homogeneousIdeal_iff]
  constructor
  · intro h z hz
    rw [eval_linearSubstitution]
    exact h _ ((transform_frameSpan_iff M L _).mpr ⟨z, hz, rfl⟩)
  · intro h v hv
    obtain ⟨z, hz, rfl⟩ := (transform_frameSpan_iff M L _).mp hv
    exact (eval_linearSubstitution M q z).symm.trans (h z hz)

private theorem inverse_substitution (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M)
    (q : Poly K) : linearSubstitution M⁻¹ (linearSubstitution M q) = q := by
  apply MvPolynomial.funext
  intro v
  rw [eval_linearSubstitution, eval_linearSubstitution, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mulVec]

/-- The node ideal after an arbitrary invertible ambient coordinate change.
The independent linear coordinates are the rows of the inverse matrix. -/
theorem transformed_pair_ideal (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M) :
    ((axisU (R := K)).transform M).homogeneousIdeal ⊓
      ((LineFrame.star (R := K)).transform M).homogeneousIdeal =
        Ideal.span ({linearPolynomial (M⁻¹ 3),
          linearPolynomial (M⁻¹ 1) * linearPolynomial (M⁻¹ 2)} : Set (Poly K)) := by
  have hPre (q : Poly K) :
      q ∈ ((axisU (R := K)).transform M).homogeneousIdeal ⊓
        ((LineFrame.star (R := K)).transform M).homogeneousIdeal ↔
      linearSubstitution M q ∈
        (axisU (R := K)).homogeneousIdeal ⊓ (LineFrame.star (R := K)).homogeneousIdeal := by
    exact and_congr (mem_transform_homogeneousIdeal_iff M axisU q)
      (mem_transform_homogeneousIdeal_iff M LineFrame.star q)
  let J := (axisU (R := K)).homogeneousIdeal ⊓ (LineFrame.star (R := K)).homogeneousIdeal
  let ψ := (linearSubstitution M⁻¹).toRingHom
  have hJ : Ideal.map ψ J =
      Ideal.span ({linearPolynomial (M⁻¹ 3),
        linearPolynomial (M⁻¹ 1) * linearPolynomial (M⁻¹ 2)} : Set (Poly K)) := by
    change Ideal.map ψ ((axisU (R := K)).homogeneousIdeal ⊓
      (LineFrame.star (R := K)).homogeneousIdeal) = _
    rw [coordinate_pair_ideal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    change Ideal.span ({linearSubstitution M⁻¹ (X 3),
      linearSubstitution M⁻¹ (X 1 * X 2)} : Set (Poly K)) = _
    simp
  rw [← hJ]
  apply le_antisymm
  · intro q hq
    have hm := Ideal.mem_map_of_mem ψ ((hPre q).mp hq)
    change linearSubstitution M⁻¹ (linearSubstitution M q) ∈ Ideal.map ψ J at hm
    simpa [inverse_substitution M hM] using hm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro q hq
    rw [Ideal.mem_comap]
    apply (hPre (ψ q)).mpr
    change linearSubstitution M (linearSubstitution M⁻¹ q) ∈ J
    have hInv : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
    have h := inverse_substitution M⁻¹ hInv q
    rw [Matrix.nonsing_inv_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)] at h
    rwa [h]

end Infinite
end HartshorneC
