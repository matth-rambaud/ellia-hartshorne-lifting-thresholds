module

public import HartshorneC.IncidenceRealizationGrid
import Mathlib.Tactic.FinCases

@[expose] public section

namespace HartshorneC

open scoped Matrix

variable {R k K : Type*} [CommRing R] [Field k] [Field K] {p : ℕ}

private theorem map_vec3 {S T : Type*} [Semiring S] [Semiring T]
    (f : S →+* T) (x y z : S) : f ∘ ![x, y, z] = ![f x, f y, f z] := by
  funext i
  fin_cases i <;> rfl

private theorem map_smul_vec {S T : Type*} [Semiring S] [Semiring T]
    (f : S →+* T) (a : S) (v : Fin 3 → S) : f ∘ (a • v) = f a • (f ∘ v) := by
  ext i
  simp [Pi.smul_apply, smul_eq_mul]

theorem map_standard_point (η : k →+* K) (ι : ZMod p →+* k) (i : PrimePoint p) :
    η ∘ (PrimeGrid.standard ι).toIncidenceGrid.markedPoint i =
      (PrimeGrid.standard (η.comp ι)).toIncidenceGrid.markedPoint i := by
  rcases i with ⟨i, j⟩ | i
  · cases j <;> simp [IncidenceGrid.markedPoint, PrimeGrid.standard, map_vec3]
  · fin_cases i <;> simp [IncidenceGrid.markedPoint, PrimeGrid.standard, map_vec3]

theorem map_standard_line (η : k →+* K) (ι : ZMod p →+* k) (L : PrimeLine p) :
    η ∘ (PrimeGrid.standard ι).toIncidenceGrid.markedLine L =
      (PrimeGrid.standard (η.comp ι)).toIncidenceGrid.markedLine L := by
  rcases L with (_ | j | i | i)
  · simp [IncidenceGrid.markedLine, PrimeGrid.standard, map_vec3]
  · cases j <;> simp [IncidenceGrid.markedLine, PrimeGrid.standard, map_vec3]
  · simp [IncidenceGrid.markedLine, PrimeGrid.standard, map_vec3]
  · simp [IncidenceGrid.markedLine, PrimeGrid.standard, map_vec3]

variable {ι : ZMod p →+* k}

/-- Undo the affine chart after extending the construction field. -/
theorem AffinePrimeGrid.point_reduction (A : AffinePrimeGrid ι) (η : k →+* K)
    (i : PrimePoint p) :
    ∃ u : Kˣ,
      (A.chart.matrix⁻¹).map η *ᵥ ![η (A.chart.x i), η (A.chart.y i), 1] =
        (u : K) • (PrimeGrid.standard (η.comp ι)).toIncidenceGrid.markedPoint i := by
  let G := (PrimeGrid.standard ι).toIncidenceGrid
  let q : Fin 3 → k := ![A.chart.x i, A.chart.y i, 1]
  have h : A.chart.matrix⁻¹ *ᵥ q = (A.chart.scale i)⁻¹ • G.markedPoint i := by
    have hpoint : G.markedPoint i = A.chart.matrix⁻¹ *ᵥ (A.chart.scale i • q) := by
      rw [← A.chart.coordinates i, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ A.chart.det_unit, Matrix.one_mulVec]
    rw [hpoint, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (A.chart.scale_ne_zero i), one_smul]
  let u := Units.mk0 ((A.chart.scale i)⁻¹) (inv_ne_zero (A.chart.scale_ne_zero i))
  refine ⟨Units.map η.toMonoidHom u, ?_⟩
  have hm := congrArg (fun v : Fin 3 → k => η ∘ v) h
  rw [map_smul_vec] at hm
  change _ = _ • η ∘ G.markedPoint i at hm
  rw [map_standard_point] at hm
  funext j
  have hj := congrFun hm j
  simp only [Function.comp_apply, η.map_mulVec] at hj
  simpa [q, map_vec3, u] using hj

/-- Undo the covector normalization after extending the construction field. -/
theorem AffinePrimeGrid.line_reduction (A : AffinePrimeGrid ι) (η : k →+* K)
    (L : PrimeLine p) :
    ∃ u : Kˣ,
      ![-η (A.slope L), 1, -η (A.intercept L)] =
        (u : K) • ((PrimeGrid.standard (η.comp ι)).toIncidenceGrid.markedLine L ᵥ*
          (A.chart.matrix⁻¹).map η) := by
  let G := (PrimeGrid.standard ι).toIncidenceGrid
  have h : ![-A.slope L, 1, -A.intercept L] =
      (↑((A.lineScale L)⁻¹) : k) • (G.markedLine L ᵥ* A.chart.matrix⁻¹) := by
    change _ = (↑((A.lineScale L)⁻¹) : k) •
      ((PrimeGrid.standard ι).toIncidenceGrid.markedLine L ᵥ* A.chart.matrix⁻¹)
    rw [A.line_coordinates L, smul_smul]
    simp
  refine ⟨Units.map η.toMonoidHom ((A.lineScale L)⁻¹), ?_⟩
  have hm := congrArg (fun v : Fin 3 → k => η ∘ v) h
  rw [map_vec3, map_smul_vec] at hm
  funext j
  have hj := congrFun hm j
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, η.map_vecMul] at hj
  rw [map_standard_line] at hj
  simpa using hj

/-- Lift the affine crossing equations over a local map. If their reductions
agree with the chart after extension of the construction field, the labelled
incidences force `p • 1 = 0` in the lifting ring. -/
theorem AffinePrimeGrid.forces_characteristic_of_affine_lift (A : AffinePrimeGrid ι)
    (η : k →+* K) (f : R →+* K) [IsLocalHom f]
    (x y : PrimePoint p → R) (a b : PrimeLine p → R)
    (hx : ∀ i, f (x i) = η (A.chart.x i)) (hy : ∀ i, f (y i) = η (A.chart.y i))
    (ha : ∀ L, f (a L) = η (A.slope L)) (hb : ∀ L, f (b L) = η (A.intercept L))
    (crossing : ∀ L i,
      (PrimeGrid.standard ι).toIncidenceGrid.markedLine L ⬝ᵥ
        (PrimeGrid.standard ι).toIncidenceGrid.markedPoint i = 0 →
          y i = a L * x i + b L) :
    (p : R) = 0 := by
  let P (i : PrimePoint p) : Fin 3 → R := ![x i, y i, 1]
  let L (l : PrimeLine p) : Fin 3 → R := ![-a l, 1, -b l]
  let H := PrimeGrid.standard ι
  have incident (l i)
      (h : H.toIncidenceGrid.markedLine l ⬝ᵥ H.toIncidenceGrid.markedPoint i = 0) :
      L l ⬝ᵥ P i = 0 := by
    simp [L, P, dotProduct, Fin.sum_univ_three, crossing l i h]
  let G : IncidenceGrid R p :=
    { E := P (.inr 0)
      F := P (.inr 1)
      D := P (.inr 2)
      point := fun i j => P (.inl (i, j))
      infinity := L (.inl ())
      row := fun j => L (.inr (.inl j))
      column := fun i => L (.inr (.inr (.inl i)))
      diagonal := fun i => L (.inr (.inr (.inr i)))
      infinity_E := incident _ _ H.infinity_E
      infinity_F := incident _ _ H.infinity_F
      infinity_D := incident _ _ H.infinity_D
      row_E := fun j => incident _ _ (H.row_E j)
      row_point := fun i j => incident _ _ (H.row_point i j)
      column_F := fun i => incident _ _ (H.column_F i)
      column_point := fun i j => incident _ _ (H.column_point i j)
      diagonal_D := fun i => incident _ _ (H.diagonal_D i)
      diagonal_lower := fun i => incident _ _ (H.diagonal_lower i)
      diagonal_upper := fun i => incident _ _ (H.diagonal_upper i) }
  let M := (A.chart.matrix⁻¹).map η
  let H' := PrimeGrid.standard (η.comp ι)
  have reduceP (i) :
      ∃ u : Kˣ, M *ᵥ (f ∘ P i) = (u : K) • H'.toIncidenceGrid.markedPoint i := by
    simpa [P, M, H', map_vec3, hx, hy] using A.point_reduction η i
  have reduceL (l) :
      ∃ u : Kˣ, f ∘ L l = (u : K) • (H'.toIncidenceGrid.markedLine l ᵥ* M) := by
    simpa [L, H', M, map_vec3, ha, hb] using A.line_reduction η l
  exact prime_grid_forces_characteristic
    (PrimeGrid.ofProjectiveReduction f M G H'
      (reduceP (.inr 0)) (reduceP (.inr 1)) (reduceP (.inr 2))
      (fun i j => reduceP (.inl (i, j))) (reduceL (.inl ()))
      (fun j => reduceL (.inr (.inl j))) (fun i => reduceL (.inr (.inr (.inl i))))
      (fun i => reduceL (.inr (.inr (.inr i)))))

end HartshorneC
