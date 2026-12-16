module

public import HartshorneC.Incidence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

@[expose] public section

namespace HartshorneC

open scoped Matrix

/-- Homogeneous representatives of the incidences used in the two-row obstruction. -/
structure IncidenceGrid (R : Type*) [CommRing R] (p : ℕ) where
  E : Fin 3 → R
  F : Fin 3 → R
  D : Fin 3 → R
  point : ZMod p → Bool → (Fin 3 → R)
  infinity : Fin 3 → R
  row : Bool → (Fin 3 → R)
  column : ZMod p → (Fin 3 → R)
  diagonal : ZMod p → (Fin 3 → R)
  infinity_E : infinity ⬝ᵥ E = 0
  infinity_F : infinity ⬝ᵥ F = 0
  infinity_D : infinity ⬝ᵥ D = 0
  row_E : ∀ j, row j ⬝ᵥ E = 0
  row_point : ∀ i j, row j ⬝ᵥ point i j = 0
  column_F : ∀ i, column i ⬝ᵥ F = 0
  column_point : ∀ i j, column i ⬝ᵥ point i j = 0
  diagonal_D : ∀ i, diagonal i ⬝ᵥ D = 0
  diagonal_lower : ∀ i, diagonal i ⬝ᵥ point i false = 0
  diagonal_upper : ∀ i, diagonal i ⬝ᵥ point (i + 1) true = 0

/-- A grid with the required nonincidences. A unit evaluation expresses
that the point is off the line in every residue field. -/
structure PrimeGrid (R : Type*) [CommRing R] (p : ℕ) extends IncidenceGrid R p where
  infinity_off_point : ∀ i j, IsUnit (infinity ⬝ᵥ point i j)
  row_off_F : ∀ j, IsUnit (row j ⬝ᵥ F)
  lower_row_off_D : IsUnit (row false ⬝ᵥ D)
  lower_row_off_upper_point : IsUnit (row false ⬝ᵥ point 0 true)
  column_off_E : ∀ i, IsUnit (column i ⬝ᵥ E)
  zero_column_off_D : IsUnit (column 0 ⬝ᵥ D)
  diagonal_off_E : ∀ i, IsUnit (diagonal i ⬝ᵥ E)

variable {R : Type*} [CommRing R] {p : ℕ}

private def PrimeGrid.frame (G : PrimeGrid R p) : Matrix (Fin 3) (Fin 3) R :=
  (Matrix.of ![G.E, G.F, G.point 0 false]).transpose

private theorem PrimeGrid.frame_isUnit (G : PrimeGrid R p) : IsUnit G.frame := by
  let tests : Matrix (Fin 3) (Fin 3) R := Matrix.of ![G.column 0, G.row false, G.infinity]
  let values : Fin 3 → R :=
    ![G.column 0 ⬝ᵥ G.E, G.row false ⬝ᵥ G.F, G.infinity ⬝ᵥ G.point 0 false]
  have hdiag : tests * G.frame = Matrix.diagonal values := by
    ext i j
    change (![G.column 0, G.row false, G.infinity] i ⬝ᵥ ![G.E, G.F, G.point 0 false] j) =
      Matrix.diagonal values i j
    fin_cases i <;> fin_cases j <;>
      simp [values, Matrix.diagonal, G.column_F, G.column_point, G.row_E, G.row_point,
        G.infinity_E, G.infinity_F]
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply isUnit_of_mul_isUnit_right (x := tests.det)
  rw [← Matrix.det_mul, hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
  exact ((G.column_off_E 0).mul (G.row_off_F false)).mul (G.infinity_off_point 0 false)

/-- Evaluate a covector on the linear combination of the three frame points. -/
private theorem PrimeGrid.eval_frame (G : PrimeGrid R p) (L v : Fin 3 → R) :
    L ⬝ᵥ (G.frame *ᵥ v) =
      (L ⬝ᵥ G.E) * v 0 + (L ⬝ᵥ G.F) * v 1 + (L ⬝ᵥ G.point 0 false) * v 2 := by
  rw [Matrix.dotProduct_mulVec]
  simp [dotProduct, Matrix.vecMul, PrimeGrid.frame, Fin.sum_univ_three]

/-- A raw realization of the two-row prime-plane incidences forces
`p • 1 = 0` over any commutative ring. -/
theorem prime_grid_forces_characteristic (G : PrimeGrid R p) : (p : R) = 0 := by
  -- The horizontal direction, vertical direction, and lower origin form a basis.
  have surjective := Matrix.mulVec_surjective_iff_isUnit.mpr G.frame_isUnit
  choose v hv using fun (i : ZMod p) (j : Bool) => surjective (G.point i j)
  obtain ⟨d, hd⟩ := surjective G.D
  have evalPoint (L : Fin 3 → R) (i : ZMod p) (j : Bool) :
      L ⬝ᵥ G.point i j =
        (L ⬝ᵥ G.E) * v i j 0 + (L ⬝ᵥ G.F) * v i j 1 +
          (L ⬝ᵥ G.point 0 false) * v i j 2 := by
    rw [← hv i j, G.eval_frame]
  have evalD (L : Fin 3 → R) :
      L ⬝ᵥ G.D =
        (L ⬝ᵥ G.E) * d 0 + (L ⬝ᵥ G.F) * d 1 + (L ⬝ᵥ G.point 0 false) * d 2 := by
    rw [← hd, G.eval_frame]
  have d_at_infinity : d 2 = 0 := by
    have h := evalD G.infinity
    simp only [G.infinity_D, G.infinity_E, G.infinity_F, zero_mul, add_zero, zero_add] at h
    exact (G.infinity_off_point 0 false).mul_left_cancel (by simpa using h.symm)
  have dxUnit : IsUnit (d 0) := by
    have h := evalD (G.column 0)
    simp only [G.column_F, G.column_point, zero_mul, add_zero] at h
    exact isUnit_of_mul_isUnit_right (h ▸ G.zero_column_off_D)
  have dyUnit : IsUnit (d 1) := by
    have h := evalD (G.row false)
    simp only [G.row_E, G.row_point, zero_mul, zero_add, add_zero] at h
    exact isUnit_of_mul_isUnit_right (h ▸ G.lower_row_off_D)

  -- Points off the line at infinity can be divided by their third coordinate.
  have zUnit (i : ZMod p) (j : Bool) : IsUnit (v i j 2) := by
    have h := evalPoint G.infinity i j
    simp only [G.infinity_E, G.infinity_F, zero_mul, zero_add] at h
    exact isUnit_of_mul_isUnit_right (h ▸ G.infinity_off_point i j)
  let invZ (i : ZMod p) (j : Bool) : R := ↑((zUnit i j).unit⁻¹)
  have invZ_mul (i : ZMod p) (j : Bool) : invZ i j * v i j 2 = 1 := by
    rw [← (zUnit i j).unit_spec]
    exact (zUnit i j).unit.inv_val
  let x (i : ZMod p) (j : Bool) : R := invZ i j * v i j 0
  let y (i : ZMod p) (j : Bool) : R := invZ i j * v i j 1
  have evalAffine (L : Fin 3 → R) (i : ZMod p) (j : Bool) :
      invZ i j * (L ⬝ᵥ G.point i j) =
        (L ⬝ᵥ G.E) * x i j + (L ⬝ᵥ G.F) * y i j + (L ⬝ᵥ G.point 0 false) := by
    rw [evalPoint L i j]
    dsimp [x, y]
    linear_combination (L ⬝ᵥ G.point 0 false) * invZ_mul i j
  have column_constant (i : ZMod p) : x i true = x i false := by
    have hlo := evalAffine (G.column i) i false
    have hhi := evalAffine (G.column i) i true
    simp only [G.column_point, mul_zero, G.column_F, zero_mul, add_zero] at hlo hhi
    apply (G.column_off_E i).mul_left_cancel
    linear_combination hlo - hhi
  have lower_height (i : ZMod p) : y i false = 0 := by
    have h := evalAffine (G.row false) i false
    simp only [G.row_point, mul_zero, G.row_E, zero_mul, zero_add, add_zero] at h
    exact (G.row_off_F false).mul_left_cancel (by simpa using h.symm)
  have upper_height (i : ZMod p) : y i true = y 0 true := by
    have hi := evalAffine (G.row true) i true
    have h0 := evalAffine (G.row true) 0 true
    simp only [G.row_point, mul_zero, G.row_E, zero_mul, zero_add] at hi h0
    apply (G.row_off_F true).mul_left_cancel
    linear_combination h0 - hi
  have upper_height_unit : IsUnit (y 0 true) := by
    have h := evalAffine (G.row false) 0 true
    simp only [G.row_E, zero_mul, zero_add, G.row_point, add_zero] at h
    have hInv : IsUnit (invZ 0 true) := Units.isUnit _
    exact isUnit_of_mul_isUnit_right (h ▸ hInv.mul G.lower_row_off_upper_point)

  -- Every diagonal crosses the same unit row gap in the same direction.
  let invDy : R := ↑(dyUnit.unit⁻¹)
  have dy_mul_inv : d 1 * invDy = 1 := by
    rw [← dyUnit.unit_spec]
    exact dyUnit.unit.val_inv
  let step : R := d 0 * y 0 true * invDy
  have step_unit : IsUnit step := (dxUnit.mul upper_height_unit).mul (Units.isUnit _)
  have successor (i : ZMod p) : x (i + 1) false = x i false + step := by
    have hDir := evalD (G.diagonal i)
    simp only [G.diagonal_D, d_at_infinity, mul_zero, add_zero] at hDir
    have hlo := evalAffine (G.diagonal i) i false
    have hhi := evalAffine (G.diagonal i) (i + 1) true
    simp only [G.diagonal_lower, mul_zero, lower_height, add_zero] at hlo
    simp only [G.diagonal_upper, mul_zero, column_constant, upper_height] at hhi
    apply (G.diagonal_off_E i).mul_left_cancel
    dsimp [step]
    linear_combination hlo - hhi + (y 0 true * invDy) * hDir +
      ((G.diagonal i ⬝ᵥ G.F) * y 0 true) * dy_mul_inv

  apply char_determined_by_unit_cyclic_step p (fun n => x (n : ZMod p) false) step step_unit
  · intro n
    simpa [Nat.cast_add] using successor (n : ZMod p)
  · simp

end HartshorneC
