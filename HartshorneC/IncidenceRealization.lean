module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HartshorneC

open scoped Matrix

variable {K α : Type*} [Field K]

/-- Affine coordinates of marked points, with both coordinate projections
injective and with the projective change of coordinates recorded. -/
structure AffinePointChart (P : α → (Fin 3 → K)) where
  matrix : Matrix (Fin 3) (Fin 3) K
  det_unit : IsUnit matrix.det
  x : α → K
  y : α → K
  x_injective : Function.Injective x
  y_injective : Function.Injective y
  scale : α → K
  scale_ne_zero : ∀ i, scale i ≠ 0
  coordinates : ∀ i, matrix *ᵥ P i = scale i • ![x i, y i, 1]

private theorem exists_chart_height [Finite α] [Infinite K]
    (P : α → (Fin 3 → K)) (hP : ∀ i, P i ≠ 0) :
    ∃ Z : Fin 3 → K, Z 0 ≠ 0 ∧ ∀ i, Z ⬝ᵥ P i ≠ 0 := by
  let tests : Option α → (Fin 3 → K) := fun i =>
    i.elim (Pi.single 0 1) P
  have htests (i : Option α) : tests i ≠ 0 := by
    cases i with
    | none => simp [tests]
    | some i => exact hP i
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) tests htests
  let Z := (dotProductEquiv K (Fin 3)).symm f
  have h_eval (i : Option α) : Z ⬝ᵥ tests i ≠ 0 := by
    change (dotProductEquiv K (Fin 3)) Z (tests i) ≠ 0
    simpa [Z] using hf i
  exact ⟨Z, by simpa [tests] using h_eval none, fun i => h_eval (some i)⟩

/-- A finite family of distinct projective points can be put in an affine
chart with pairwise distinct abscissae and pairwise distinct ordinates. -/
theorem exists_affinePointChart [Finite α] [Infinite K]
    (P : α → (Fin 3 → K)) (hP : ∀ i, P i ≠ 0)
    (hDistinct : ∀ i j, i ≠ j → ∀ c : K, P i ≠ c • P j) :
    Nonempty (AffinePointChart P) := by
  obtain ⟨Z, hZ₀, hZ⟩ := exists_chart_height P hP
  let Q : α → (Fin 3 → K) := fun i => (Z ⬝ᵥ P i)⁻¹ • P i
  have ZQ (i : α) : Z ⬝ᵥ Q i = 1 := by
    dsimp [Q]
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (hZ i)]
  have scale_Q (i : α) : (Z ⬝ᵥ P i) • Q i = P i := by
    dsimp [Q]
    rw [smul_smul, mul_inv_cancel₀ (hZ i), one_smul]
  have Q_injective : Function.Injective Q := by
    intro i j h
    by_contra hij
    apply hDistinct i j hij ((Z ⬝ᵥ P i) * (Z ⬝ᵥ P j)⁻¹)
    calc
      P i = (Z ⬝ᵥ P i) • Q i := (scale_Q i).symm
      _ = (Z ⬝ᵥ P i) • Q j := congrArg _ h
      _ = ((Z ⬝ᵥ P i) * (Z ⬝ᵥ P j)⁻¹) • P j := by
        dsimp [Q]
        rw [smul_smul]
  let forbidden : α × α → K := fun (i, j) => (Q j 1 - Q i 1) / (Q i 2 - Q j 2)
  have finiteBad : (Set.range forbidden).Finite := Set.finite_range forbidden
  obtain ⟨s, hs⟩ := finiteBad.exists_notMem
  obtain ⟨t, ht⟩ := (finiteBad.insert s).exists_notMem
  have htBad : t ∉ Set.range forbidden := fun h => ht (Set.mem_insert_of_mem _ h)
  have hts : t ≠ s := fun h => ht (h ▸ Set.mem_insert s (Set.range forbidden))
  have separates (a : K) (ha : a ∉ Set.range forbidden) :
      Function.Injective (fun i => Q i 1 + a * Q i 2) := by
    intro i j h
    apply Q_injective
    by_cases h2 : Q i 2 = Q j 2
    · have h1 : Q i 1 = Q j 1 := by
        apply add_right_cancel (b := a * Q j 2)
        simpa [h2] using h
      have h0 : Q i 0 = Q j 0 := by
        have hQi := ZQ i
        have hQj := ZQ j
        simp only [dotProduct, Fin.sum_univ_three] at hQi hQj
        rw [h1, h2] at hQi
        apply mul_left_cancel₀ hZ₀
        linear_combination hQi - hQj
      funext k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · exfalso
      apply ha
      refine ⟨(i, j), (eq_div_iff (sub_ne_zero.mpr h2)).mpr ?_ |>.symm⟩
      linear_combination h
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, 1, s], ![0, 1, t], Z]
  have det_M : M.det = (t - s) * Z 0 := by
    simp [Matrix.det_fin_three, M]
    ring
  have det_unit : IsUnit M.det := by
    rw [det_M]
    exact (Ne.isUnit (sub_ne_zero.mpr hts)).mul hZ₀.isUnit
  refine ⟨⟨M, det_unit, fun i => Q i 1 + s * Q i 2, fun i => Q i 1 + t * Q i 2,
    separates s hs, separates t htBad, fun i => Z ⬝ᵥ P i, hZ, ?_⟩⟩
  intro i
  have hQ : M *ᵥ Q i = ![Q i 1 + s * Q i 2, Q i 1 + t * Q i 2, 1] := by
    funext j
    fin_cases j
    · change ![0, 1, s] ⬝ᵥ Q i = _
      simp [dotProduct, Fin.sum_univ_three]
    · change ![0, 1, t] ⬝ᵥ Q i = _
      simp [dotProduct, Fin.sum_univ_three]
    · exact ZQ i
  rw [← hQ, ← Matrix.mulVec_smul, scale_Q]

variable {P : α → (Fin 3 → K)}

/-- Evaluate the transformed line on the affine representative of a marked point. -/
theorem AffinePointChart.line_evaluation (A : AffinePointChart P) (L : Fin 3 → K) (i : α) :
    (L ᵥ* A.matrix⁻¹) ⬝ᵥ ![A.x i, A.y i, 1] = (A.scale i)⁻¹ * (L ⬝ᵥ P i) := by
  have h : A.scale i * ((L ᵥ* A.matrix⁻¹) ⬝ᵥ ![A.x i, A.y i, 1]) = L ⬝ᵥ P i := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← A.coordinates i, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ A.det_unit, Matrix.one_mulVec]
  apply mul_left_cancel₀ (A.scale_ne_zero i)
  rw [h, ← mul_assoc, mul_inv_cancel₀ (A.scale_ne_zero i), one_mul]

/-- A nonzero line covector through two distinct marked points has finite
nonzero slope. Its affine equation is a unit normalization of the transformed
covector, so the coordinate change preserves every marked incidence. -/
theorem AffinePointChart.exists_line_equation (A : AffinePointChart P)
    (L : Fin 3 → K) (hL : L ≠ 0) {i j : α} (hij : i ≠ j)
    (hi : L ⬝ᵥ P i = 0) (hj : L ⬝ᵥ P j = 0) :
    ∃ a b : K, a ≠ 0 ∧ ∃ u : Kˣ, L ᵥ* A.matrix⁻¹ = (u : K) • ![-a, 1, -b] := by
  let c := L ᵥ* A.matrix⁻¹
  have heval (k : α) (hk : L ⬝ᵥ P k = 0) :
      c 0 * A.x k + c 1 * A.y k + c 2 = 0 := by
    have h := A.line_evaluation L k
    rw [hk, mul_zero] at h
    simpa [c, dotProduct, Fin.sum_univ_three] using h
  have hc : c ≠ 0 := by
    intro h
    apply hL
    calc
      L = L ᵥ* (A.matrix⁻¹ * A.matrix) := by
        rw [Matrix.nonsing_inv_mul _ A.det_unit, Matrix.vecMul_one]
      _ = c ᵥ* A.matrix := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [h, Matrix.zero_vecMul]
  have hxy : c 0 * (A.x i - A.x j) + c 1 * (A.y i - A.y j) = 0 := by
    linear_combination heval i hi - heval j hj
  have hCoeffs : ¬ (c 0 = 0 ∧ c 1 = 0) := by
    rintro ⟨h0, h1⟩
    have h2 : c 2 = 0 := by simpa [h0, h1] using heval i hi
    apply hc
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have h0 : c 0 ≠ 0 := by
    intro h
    apply hCoeffs
    refine ⟨h, ?_⟩
    rw [h, zero_mul, zero_add, mul_eq_zero] at hxy
    exact hxy.resolve_right (sub_ne_zero.mpr (A.y_injective.ne hij))
  have h1 : c 1 ≠ 0 := by
    intro h
    rw [h, zero_mul, add_zero, mul_eq_zero] at hxy
    exact h0 (hxy.resolve_right (sub_ne_zero.mpr (A.x_injective.ne hij)))
  refine ⟨-(c 0 / c 1), -(c 2 / c 1), neg_ne_zero.mpr (div_ne_zero h0 h1),
    Units.mk0 (c 1) h1, ?_⟩
  change c = c 1 • ![-(-(c 0 / c 1)), 1, -(-(c 2 / c 1))]
  funext k
  fin_cases k <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm, h1]

end HartshorneC
