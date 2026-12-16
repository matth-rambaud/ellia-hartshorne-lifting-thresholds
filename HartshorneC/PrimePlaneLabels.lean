module

public import HartshorneC.Configuration
import Mathlib.Tactic.FinCases

/-! Projectively distinct homogeneous representatives for the two-row marking. -/

@[expose] public section

namespace HartshorneC.PrimePlane

variable {p : ℕ} {K : Type*} [Field K]

def pointRep (ι : ZMod p →+* K) (i : PrimePoint p) : Fin 3 → K :=
  (PrimeGrid.standard ι).toIncidenceGrid.markedPoint i

def lineRep (ι : ZMod p →+* K) (i : PrimeLine p) : Fin 3 → K :=
  (PrimeGrid.standard ι).toIncidenceGrid.markedLine i

private def HasUnitPivot (lt : Fin 3 → Fin 3 → Prop) (v : Fin 3 → K) : Prop :=
  ∃ i, v i = 1 ∧ ∀ j, lt i j → v j = 0

private theorem ne_zero_of_pivot {lt : Fin 3 → Fin 3 → Prop}
    {v : Fin 3 → K} (h : HasUnitPivot lt v) :
    v ≠ 0 := by
  obtain ⟨i, hi, _⟩ := h
  intro hz
  exact one_ne_zero (hi.symm.trans (congrFun hz i))

private theorem eq_of_smul_of_pivot {lt : Fin 3 → Fin 3 → Prop}
    (htrich : ∀ i j, lt i j ∨ i = j ∨ lt j i)
    {v w : Fin 3 → K} (hv : HasUnitPivot lt v) (hw : HasUnitPivot lt w)
    {c : K} (he : v = c • w) : v = w := by
  obtain ⟨i, hi, hvi⟩ := hv
  obtain ⟨j, hj, hwj⟩ := hw
  have hc : c ≠ 0 := by
    intro hz
    have h := congrFun he i
    simp [hz, hi] at h
  have hij : i = j := by
    rcases htrich i j with hij | hij | hij
    · have h := congrFun he j
      simp [Pi.smul_apply, smul_eq_mul, hvi j hij, hj] at h
      exact (hc h.symm).elim
    · exact hij
    · have h := congrFun he i
      simp [Pi.smul_apply, smul_eq_mul, hi, hwj i hij] at h
  subst j
  have hc' : c = 1 := by
    have h := congrFun he i
    simpa [Pi.smul_apply, smul_eq_mul, hi, hj, eq_comm] using h
  simpa [hc'] using he

private theorem point_pivot (ι : ZMod p →+* K) (i : PrimePoint p) :
    HasUnitPivot (· < ·) (pointRep ι i) := by
  rcases i with ⟨x, b⟩ | j
  · refine ⟨2, by simp [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard], ?_⟩
    intro j hj
    exact (not_lt_of_ge (Fin.le_last j) hj).elim
  · fin_cases j
    · refine ⟨0, by simp [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard], ?_⟩
      intro j hj
      fin_cases j <;> simp_all [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard]
    · refine ⟨1, by simp [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard], ?_⟩
      intro j hj
      fin_cases j <;> simp_all [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard]
    · refine ⟨1, by simp [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard], ?_⟩
      intro j hj
      fin_cases j <;> simp_all [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard]

private theorem line_pivot (ι : ZMod p →+* K) (i : PrimeLine p) :
    HasUnitPivot (· > ·) (lineRep ι i) := by
  rcases i with (_ | b | x | x)
  · refine ⟨2, by simp [lineRep, IncidenceGrid.markedLine, PrimeGrid.standard], ?_⟩
    intro j hj
    fin_cases j <;> simp_all [lineRep, IncidenceGrid.markedLine, PrimeGrid.standard]
  · refine ⟨1, by simp [lineRep, IncidenceGrid.markedLine, PrimeGrid.standard], ?_⟩
    intro j hj
    fin_cases j <;> simp_all [lineRep, IncidenceGrid.markedLine, PrimeGrid.standard]
  · refine ⟨0, by simp [lineRep, IncidenceGrid.markedLine, PrimeGrid.standard], ?_⟩
    intro j hj
    exact (Fin.not_lt_zero j hj).elim
  · refine ⟨0, by simp [lineRep, IncidenceGrid.markedLine, PrimeGrid.standard], ?_⟩
    intro j hj
    exact (Fin.not_lt_zero j hj).elim

theorem pointRep_ne_zero (ι : ZMod p →+* K) (i : PrimePoint p) : pointRep ι i ≠ 0 :=
  ne_zero_of_pivot (point_pivot ι i)

theorem lineRep_ne_zero (ι : ZMod p →+* K) (i : PrimeLine p) : lineRep ι i ≠ 0 :=
  ne_zero_of_pivot (line_pivot ι i)

theorem pointRep_injective (ι : ZMod p →+* K) (hι : Function.Injective ι) :
    Function.Injective (pointRep ι) := by
  intro i j h
  rcases i with ⟨i, b⟩ | i <;> rcases j with ⟨j, c⟩ | j
  · have h0 := congrFun h 0
    simp only [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard,
      Matrix.cons_val_zero] at h0
    have hij := hι h0
    subst j
    have h1 := congrFun h 1
    cases b <;> cases c <;> simp_all [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard]
  · have h2 := congrFun h 2
    fin_cases j <;> simp [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard] at h2
  · have h2 := congrFun h 2
    fin_cases i <;> simp [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard] at h2
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> fin_cases j <;>
      simp_all [pointRep, IncidenceGrid.markedPoint, PrimeGrid.standard]

theorem lineRep_injective (ι : ZMod p →+* K) (hι : Function.Injective ι) :
    Function.Injective (lineRep ι) := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rcases i with (_ | b | i | i) <;> rcases j with (_ | c | j | j)
  all_goals simp_all [lineRep, IncidenceGrid.markedLine, PrimeGrid.standard]
  · cases b <;> cases c <;> simp_all
  · exact hι h
  · exact hι h

/-- Distinct marked point labels are projectively distinct. -/
theorem pointRep_eq_of_smul (ι : ZMod p →+* K) (hι : Function.Injective ι)
    {i j : PrimePoint p} {c : K} (h : pointRep ι i = c • pointRep ι j) : i = j :=
  pointRep_injective ι hι (eq_of_smul_of_pivot lt_trichotomy (point_pivot ι i) (point_pivot ι j) h)

/-- Distinct marked covector labels are projectively distinct. -/
theorem lineRep_eq_of_smul (ι : ZMod p →+* K) (hι : Function.Injective ι)
    {i j : PrimeLine p} {c : K} (h : lineRep ι i = c • lineRep ι j) : i = j :=
  lineRep_injective ι hι (eq_of_smul_of_pivot
    (fun i j => lt_trichotomy j i |>.imp_right (Or.imp_left Eq.symm))
    (line_pivot ι i) (line_pivot ι j) h)

#print axioms pointRep_eq_of_smul
#print axioms lineRep_eq_of_smul

end HartshorneC.PrimePlane
