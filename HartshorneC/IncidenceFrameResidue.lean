module

public import HartshorneC.IncidenceFrame
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

namespace HartshorneC

open scoped Matrix

variable {R K : Type*} [CommRing R] [CommRing K] {p : ℕ}

/-- A point-line unit nonincidence pulls back through a local map. The point
coordinates are pushed forward by the matrix and the covector pulled back. -/
theorem isUnit_evaluation_of_projective_reduction (f : R →+* K) [IsLocalHom f]
    (M : Matrix (Fin 3) (Fin 3) K) {L P : Fin 3 → R} {L₀ P₀ : Fin 3 → K}
    (hL : ∃ u : Kˣ, f ∘ L = (u : K) • (L₀ ᵥ* M))
    (hP : ∃ u : Kˣ, M *ᵥ (f ∘ P) = (u : K) • P₀)
    (h : IsUnit (L₀ ⬝ᵥ P₀)) : IsUnit (L ⬝ᵥ P) := by
  obtain ⟨u, hu⟩ := hL
  obtain ⟨v, hv⟩ := hP
  apply (isUnit_map_iff f _).mp
  rw [f.map_dotProduct]
  change IsUnit ((f ∘ L) ⬝ᵥ (f ∘ P))
  rw [hu, smul_dotProduct, ← Matrix.dotProduct_mulVec, hv, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  exact u.isUnit.mul (v.isUnit.mul h)

/-- Recover all unit nonincidences from any projectively equivalent reduction
under a local map, such as the residue map of a local ring. -/
def PrimeGrid.ofProjectiveReduction (f : R →+* K) [IsLocalHom f]
    (M : Matrix (Fin 3) (Fin 3) K) (G : IncidenceGrid R p) (H : PrimeGrid K p)
    (hE : ∃ u : Kˣ, M *ᵥ (f ∘ G.E) = (u : K) • H.E)
    (hF : ∃ u : Kˣ, M *ᵥ (f ∘ G.F) = (u : K) • H.F)
    (hD : ∃ u : Kˣ, M *ᵥ (f ∘ G.D) = (u : K) • H.D)
    (hPoint : ∀ i j, ∃ u : Kˣ, M *ᵥ (f ∘ G.point i j) = (u : K) • H.point i j)
    (hInfinity : ∃ u : Kˣ, f ∘ G.infinity = (u : K) • (H.infinity ᵥ* M))
    (hRow : ∀ j, ∃ u : Kˣ, f ∘ G.row j = (u : K) • (H.row j ᵥ* M))
    (hColumn : ∀ i, ∃ u : Kˣ, f ∘ G.column i = (u : K) • (H.column i ᵥ* M))
    (hDiagonal : ∀ i, ∃ u : Kˣ, f ∘ G.diagonal i = (u : K) • (H.diagonal i ᵥ* M)) :
    PrimeGrid R p where
  toIncidenceGrid := G
  infinity_off_point i j :=
    isUnit_evaluation_of_projective_reduction f M hInfinity (hPoint i j)
      (H.infinity_off_point i j)
  row_off_F j :=
    isUnit_evaluation_of_projective_reduction f M (hRow j) hF (H.row_off_F j)
  lower_row_off_D :=
    isUnit_evaluation_of_projective_reduction f M (hRow false) hD H.lower_row_off_D
  lower_row_off_upper_point :=
    isUnit_evaluation_of_projective_reduction f M (hRow false) (hPoint 0 true)
      H.lower_row_off_upper_point
  column_off_E i :=
    isUnit_evaluation_of_projective_reduction f M (hColumn i) hE (H.column_off_E i)
  zero_column_off_D :=
    isUnit_evaluation_of_projective_reduction f M (hColumn 0) hD H.zero_column_off_D
  diagonal_off_E i :=
    isUnit_evaluation_of_projective_reduction f M (hDiagonal i) hE (H.diagonal_off_E i)

/-- The chosen two rows, verticals, and diagonals of the prime plane after
embedding its prime ring into the coordinate ring. -/
def PrimeGrid.standard (ι : ZMod p →+* K) : PrimeGrid K p where
  E := ![1, 0, 0]
  F := ![0, 1, 0]
  D := ![1, 1, 0]
  point i j := ![ι i, if j then 1 else 0, 1]
  infinity := ![0, 0, 1]
  row j := ![0, 1, if j then -1 else 0]
  column i := ![1, 0, -ι i]
  diagonal i := ![1, -1, -ι i]
  infinity_E := by simp [dotProduct, Fin.sum_univ_three]
  infinity_F := by simp [dotProduct, Fin.sum_univ_three]
  infinity_D := by simp [dotProduct, Fin.sum_univ_three]
  row_E j := by simp [dotProduct, Fin.sum_univ_three]
  row_point i j := by cases j <;> simp [dotProduct, Fin.sum_univ_three]
  column_F i := by simp [dotProduct, Fin.sum_univ_three]
  column_point i j := by simp [dotProduct, Fin.sum_univ_three]
  diagonal_D i := by simp [dotProduct, Fin.sum_univ_three]
  diagonal_lower i := by simp [dotProduct, Fin.sum_univ_three]
  diagonal_upper i := by simp [dotProduct, Fin.sum_univ_three, add_assoc]
  infinity_off_point i j := by simp [dotProduct, Fin.sum_univ_three]
  row_off_F j := by simp [dotProduct, Fin.sum_univ_three]
  lower_row_off_D := by simp [dotProduct, Fin.sum_univ_three]
  lower_row_off_upper_point := by simp [dotProduct, Fin.sum_univ_three]
  column_off_E i := by simp [dotProduct, Fin.sum_univ_three]
  zero_column_off_D := by simp [dotProduct, Fin.sum_univ_three]
  diagonal_off_E i := by simp [dotProduct, Fin.sum_univ_three]

end HartshorneC
