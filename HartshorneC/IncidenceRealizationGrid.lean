module

public import HartshorneC.IncidenceRealization
public import HartshorneC.IncidenceFrameResidue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HartshorneC

open scoped Matrix

variable {K : Type*} [Field K] {p : ℕ}

/-- The affine grid points followed by the three directions `E, F, D`. -/
abbrev PrimePoint (p : ℕ) := (ZMod p × Bool) ⊕ Fin 3

/-- The line at infinity, the rows, the verticals, and the diagonals. -/
abbrev PrimeLine (p : ℕ) := Unit ⊕ (Bool ⊕ (ZMod p ⊕ ZMod p))

def IncidenceGrid.markedPoint (G : IncidenceGrid K p) : PrimePoint p → (Fin 3 → K)
  | .inl (i, j) => G.point i j
  | .inr j => ![G.E, G.F, G.D] j

def IncidenceGrid.markedLine (G : IncidenceGrid K p) : PrimeLine p → (Fin 3 → K)
  | .inl _ => G.infinity
  | .inr (.inl j) => G.row j
  | .inr (.inr (.inl i)) => G.column i
  | .inr (.inr (.inr i)) => G.diagonal i

theorem IncidenceGrid.markedLine_has_two_points (G : IncidenceGrid K p) (L : PrimeLine p) :
    ∃ i j : PrimePoint p, i ≠ j ∧ G.markedLine L ⬝ᵥ G.markedPoint i = 0 ∧
      G.markedLine L ⬝ᵥ G.markedPoint j = 0 := by
  rcases L with (_ | j | i | i)
  · exact ⟨.inr 0, .inr 1, by simp, G.infinity_E, G.infinity_F⟩
  · exact ⟨.inr 0, .inl (0, j), by simp, G.row_E j, G.row_point 0 j⟩
  · exact ⟨.inr 1, .inl (i, false), by simp, G.column_F i, G.column_point i false⟩
  · exact ⟨.inr 2, .inl (i, false), by simp, G.diagonal_D i, G.diagonal_lower i⟩

variable (ι : ZMod p →+* K)

private theorem standardPoint_ne_zero (i : PrimePoint p) :
    (PrimeGrid.standard ι).toIncidenceGrid.markedPoint i ≠ 0 := by
  rcases i with ⟨i, j⟩ | i
  · intro h
    have H := congrFun h (2 : Fin 3)
    simp [IncidenceGrid.markedPoint, PrimeGrid.standard] at H
  · intro h
    fin_cases i
    · have H := congrFun h (0 : Fin 3)
      simp [IncidenceGrid.markedPoint, PrimeGrid.standard] at H
    · have H := congrFun h (1 : Fin 3)
      simp [IncidenceGrid.markedPoint, PrimeGrid.standard] at H
    · have H := congrFun h (0 : Fin 3)
      simp [IncidenceGrid.markedPoint, PrimeGrid.standard] at H

private theorem standardPoint_nonproportional (hι : Function.Injective ι)
    (i j : PrimePoint p) (hij : i ≠ j) (c : K) :
    (PrimeGrid.standard ι).toIncidenceGrid.markedPoint i ≠
      c • (PrimeGrid.standard ι).toIncidenceGrid.markedPoint j := by
  intro h
  rcases i with ⟨i, b⟩ | i <;> rcases j with ⟨j, d⟩ | j
  · have hc : 1 = c := by
      simpa [IncidenceGrid.markedPoint, PrimeGrid.standard, smul_eq_mul] using
        congrFun h (2 : Fin 3)
    subst c
    simp only [one_smul] at h
    have h0 : ι i = ι j := by
      simpa [IncidenceGrid.markedPoint, PrimeGrid.standard] using congrFun h (0 : Fin 3)
    have h1 : b = d := by
      have H := congrFun h (1 : Fin 3)
      cases b <;> cases d <;> simp_all [IncidenceGrid.markedPoint, PrimeGrid.standard]
    subst d
    exact hij (by rw [hι h0])
  · fin_cases j <;>
      simpa [IncidenceGrid.markedPoint, PrimeGrid.standard, smul_eq_mul] using
        congrFun h (2 : Fin 3)
  · fin_cases i <;> (
      have hc : c = 0 := by
        simpa [IncidenceGrid.markedPoint, PrimeGrid.standard, smul_eq_mul, eq_comm] using
          congrFun h (2 : Fin 3)
      exact standardPoint_ne_zero ι _ (by simpa [hc] using h))
  · fin_cases i <;> fin_cases j
    all_goals first
    | exact hij rfl
    | have h0 := congrFun h (0 : Fin 3)
      have h1 := congrFun h (1 : Fin 3)
      first
      | simpa [IncidenceGrid.markedPoint, PrimeGrid.standard, smul_eq_mul] using h0
      | simpa [IncidenceGrid.markedPoint, PrimeGrid.standard, smul_eq_mul] using h1
      | simp [IncidenceGrid.markedPoint, PrimeGrid.standard, smul_eq_mul] at h0 h1
        first
        | exact zero_ne_one (h0.trans h1.symm)
        | exact one_ne_zero (h0.trans h1.symm)

private theorem standardLine_ne_zero (L : PrimeLine p) :
    (PrimeGrid.standard ι).toIncidenceGrid.markedLine L ≠ 0 := by
  rcases L with (_ | j | i | i) <;> intro h
  · have H := congrFun h (2 : Fin 3)
    simp [IncidenceGrid.markedLine, PrimeGrid.standard] at H
  · have H := congrFun h (1 : Fin 3)
    simp [IncidenceGrid.markedLine, PrimeGrid.standard] at H
  · have H := congrFun h (0 : Fin 3)
    simp [IncidenceGrid.markedLine, PrimeGrid.standard] at H
  · have H := congrFun h (0 : Fin 3)
    simp [IncidenceGrid.markedLine, PrimeGrid.standard] at H

/-- An affine realization of the marked prime-plane grid, with its projective
transformation and the unit normalizations of its covectors. -/
structure AffinePrimeGrid (ι : ZMod p →+* K) where
  chart : AffinePointChart (PrimeGrid.standard ι).toIncidenceGrid.markedPoint
  slope : PrimeLine p → K
  intercept : PrimeLine p → K
  slope_ne_zero : ∀ L, slope L ≠ 0
  lineScale : PrimeLine p → Kˣ
  line_coordinates : ∀ L,
    (PrimeGrid.standard ι).toIncidenceGrid.markedLine L ᵥ* chart.matrix⁻¹ =
      (lineScale L : K) • ![-slope L, 1, -intercept L]

/-- Every embedding of the prime ring into an infinite field yields the
two-row incidence configuration in an affine chart. -/
theorem exists_affinePrimeGrid [Finite (ZMod p)] [Infinite K] (hι : Function.Injective ι) :
    Nonempty (AffinePrimeGrid ι) := by
  let G := (PrimeGrid.standard ι).toIncidenceGrid
  obtain ⟨chart⟩ := exists_affinePointChart G.markedPoint (standardPoint_ne_zero ι)
    (standardPoint_nonproportional ι hι)
  have ex (L : PrimeLine p) :
      ∃ a b : K, a ≠ 0 ∧ ∃ u : Kˣ,
        G.markedLine L ᵥ* chart.matrix⁻¹ = (u : K) • ![-a, 1, -b] := by
    obtain ⟨i, j, hij, hi, hj⟩ := G.markedLine_has_two_points L
    exact chart.exists_line_equation (G.markedLine L) (standardLine_ne_zero ι L) hij hi hj
  choose a b ha u hu using ex
  exact ⟨⟨chart, a, b, ha, u, hu⟩⟩

/-- The affine equation holds exactly when the corresponding original
homogeneous evaluation vanishes. -/
theorem AffinePrimeGrid.incident_iff {ι : ZMod p →+* K} (A : AffinePrimeGrid ι)
    (L : PrimeLine p) (i : PrimePoint p) :
    ((PrimeGrid.standard ι).toIncidenceGrid.markedLine L ⬝ᵥ
      (PrimeGrid.standard ι).toIncidenceGrid.markedPoint i = 0) ↔
      A.chart.y i = A.slope L * A.chart.x i + A.intercept L := by
  have h := A.chart.line_evaluation ((PrimeGrid.standard ι).toIncidenceGrid.markedLine L) i
  rw [A.line_coordinates L, smul_dotProduct, smul_eq_mul] at h
  have normalized_eval :
      ![-A.slope L, 1, -A.intercept L] ⬝ᵥ ![A.chart.x i, A.chart.y i, 1] =
        -A.slope L * A.chart.x i + A.chart.y i - A.intercept L := by
    simp [dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
  rw [normalized_eval] at h
  constructor
  · intro hi
    rw [hi, mul_zero] at h
    have h' := (mul_eq_zero.mp h).resolve_left (A.lineScale L).ne_zero
    linear_combination h'
  · intro hi
    rw [hi] at h
    have hz : -A.slope L * A.chart.x i +
        (A.slope L * A.chart.x i + A.intercept L) - A.intercept L = 0 := by ring
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (A.chart.scale_ne_zero i))

/-- The specialization to any infinite field of positive characteristic. -/
theorem exists_affinePrimeGrid_of_char [NeZero p] [CharP K p] [Infinite K] :
    Nonempty (AffinePrimeGrid (ZMod.castHom (dvd_refl p) K)) :=
  exists_affinePrimeGrid _ (ZMod.castHom_injective K)

end HartshorneC
