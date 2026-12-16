module

public import HartshorneC.IncidenceEquations
public import HartshorneC.PinchLineAlgebra
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

/-- The four coefficients of a degree-one form. -/
def linearFormCoefficients (q : grading R 1) (i : Fin 4) : R :=
  (q : Poly R).coeff (Finsupp.single i 1)

private theorem linearForm_eq_sum (q : grading R 1) :
    (q : Poly R) = ∑ i, C (linearFormCoefficients q i) * X i := by
  classical
  have hq := (mem_homogeneousSubmodule 1 (q : Poly R)).mp q.property
  ext d
  by_cases hd : d.degree = 1
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp (by exact hd)
    simp [linearFormCoefficients, coeff_C_mul, coeff_X,
      Finsupp.single_left_inj one_ne_zero]
  · have hs : (∑ i : Fin 4, C (linearFormCoefficients q i) * X i).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ i)
    rw [hq.coeff_eq_zero hd, hs.coeff_eq_zero hd]

/-- Evaluate a homogeneous linear form as a dot product after any coefficient map. -/
theorem eval₂_linearForm_eq_dotProduct (f : R →+* S) (q : grading R 1) (v : Fin 4 → S) :
    (q : Poly R).eval₂ f v = (f ∘ linearFormCoefficients q) ⬝ᵥ v := by
  change eval₂Hom f v (q : Poly R) = _
  rw [linearForm_eq_sum q]
  simp [dotProduct]

@[simp] theorem linearFormCoefficients_reduce (f : R →+* S) (q : grading R 1) :
    linearFormCoefficients (GradedRingHom.gradedAddHom (polyRed f) 1 q) =
      f ∘ linearFormCoefficients q := by
  funext i
  exact MvPolynomial.coeff_map f _ _

/-- Two independent homogeneous linear forms, with two free coordinates
and an invertible block on the other two. -/
structure LineFormPair (R : Type) [CommRing R] where
  first : grading R 1
  second : grading R 1
  columns : Fin 2 ⊕ Fin 2 ≃ Fin 4
  nonpivot_unit : IsUnit ((Matrix.of
    ![linearFormCoefficients first, linearFormCoefficients second]).submatrix id
      (columns ∘ Sum.inr))

namespace LineFormPair

def equations (E : LineFormPair R) : LineEquations R where
  coefficients := Matrix.of ![linearFormCoefficients E.first, linearFormCoefficients E.second]
  columns := E.columns
  nonpivot_unit := E.nonpivot_unit

abbrev frame (E : LineFormPair R) : LineFrame R := E.equations.frame

theorem map_mulVec_eq_zero_iff_eval₂ (E : LineFormPair R) (f : R →+* S) (v : Fin 4 → S) :
    E.equations.coefficients.map f *ᵥ v = 0 ↔
      (E.first : Poly R).eval₂ f v = 0 ∧ (E.second : Poly R).eval₂ f v = 0 := by
  rw [eval₂_linearForm_eq_dotProduct, eval₂_linearForm_eq_dotProduct]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1

/-- Vanishing of both lifted equations is equivalent to membership in the
parametrized line, including after arbitrary base change. -/
theorem eval₂_eq_zero_iff (E : LineFormPair R) (f : R →+* S) (v : Fin 4 → S) :
    ((E.first : Poly R).eval₂ f v = 0 ∧ (E.second : Poly R).eval₂ f v = 0) ↔
      ∃ s t : S, (E.frame.map f).atCoords s t = v :=
  (E.map_mulVec_eq_zero_iff_eval₂ f v).symm.trans (E.equations.map_mulVec_eq_zero_iff f v)

theorem mapped_crosses_of_common_zero [IsLocalRing S] (E E' : LineFormPair R)
    (f : R →+* S) (v : Fin 4 → S) (hv : ∃ i, IsUnit (v i))
    (hE : (E.first : Poly R).eval₂ f v = 0 ∧ (E.second : Poly R).eval₂ f v = 0)
    (hE' : (E'.first : Poly R).eval₂ f v = 0 ∧ (E'.second : Poly R).eval₂ f v = 0) :
    (E.frame.map f).crosses (E'.frame.map f) :=
  E.equations.mapped_crosses_of_common_kernel E'.equations f v hv
    ((E.map_mulVec_eq_zero_iff_eval₂ f v).mpr hE)
    ((E'.map_mulVec_eq_zero_iff_eval₂ f v).mpr hE')

end LineFormPair

/-- A partition of the four coordinates into the pivot and nonpivot pairs. -/
def coordinateSplit (i j ℓ m : Fin 4)
    (hij : i ≠ j) (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j)
    (hmi : m ≠ i) (hmj : m ≠ j) (hℓm : ℓ ≠ m) :
    Fin 2 ⊕ Fin 2 ≃ Fin 4 := by
  let f : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim ![i, j] ![ℓ, m]
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by decide⟩)
  intro a b hab
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp_all [f, hij.symm, hℓi.symm, hℓj.symm, hmi.symm, hmj.symm, hℓm.symm]

variable {K : Type} [Field K]

/-- A pair of lifted linear forms, with the reduced frame identified up to
an invertible change of its two basis vectors. -/
structure LiftedLineEquations (red : R →+* K) (L : LineFrame K) extends LineFormPair R where
  reduction : (toLineFormPair.frame.map red).HasRebase L

abbrev LiftedLineEquations.frame {red : R →+* K} {L : LineFrame K}
    (E : LiftedLineEquations red L) : LineFrame R := E.toLineFormPair.frame

namespace LineFrame.UnitMinor

variable {L : LineFrame K}

theorem independent_of_unitMinor (P : L.UnitMinor) : L.independent := by
  intro s t h
  let B : Matrix (Fin 2) (Fin 2) K := !![L.first P.i, L.second P.i; L.first P.j, L.second P.j]
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (by
    simpa [Matrix.det_fin_two, B, LineFrame.coordMinor, mul_comm] using P.isUnit_det)
  have he : B *ᵥ ![s, t] = B *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    funext j
    fin_cases j
    · simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, LineFrame.atCoords, mul_comm] using
        congrFun h P.i
    · simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, LineFrame.atCoords, mul_comm] using
        congrFun h P.j
  have hz := Matrix.mulVec_injective_of_isUnit hB he
  exact ⟨congrFun hz 0, congrFun hz 1⟩

theorem equation_eval₂_atCoords (P : L.UnitMinor) (ℓ : Fin 4) (s t : K) :
    (P.equation ℓ : Poly K).eval₂ (RingHom.id K) (L.atCoords s t) = 0 := by
  have h := congrArg (fun q : MvPolynomial (Fin 2) K => q.eval ![s, t])
    (P.lineGradedMap_equation ℓ)
  change eval ![s, t] (eval₂ C L.coordImage (P.equation ℓ : Poly K)) = eval ![s, t] 0 at h
  rw [eval_eval₂, map_zero] at h
  have hC : (eval ![s, t]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
    ext a
    simp
  rw [hC] at h
  have heval : (fun i => eval ![s, t] (L.coordImage i)) = L.atCoords s t := by
    funext i
    simp [LineFrame.coordImage, LineFrame.atCoords, mul_comm]
  rwa [heval] at h

/-- Lift the line frame from the two equations with the prescribed
nonpivot reductions. -/
def equationsOfReductions (P : L.UnitMinor) (red : R →+* K) [IsLocalHom red]
    {ℓ m : Fin 4} (hℓi : ℓ ≠ P.i) (hℓj : ℓ ≠ P.j)
    (hmi : m ≠ P.i) (hmj : m ≠ P.j) (hℓm : ℓ ≠ m)
    (q₁ q₂ : grading R 1)
    (hq₁ : GradedRingHom.gradedAddHom (polyRed red) 1 q₁ = P.equation ℓ)
    (hq₂ : GradedRingHom.gradedAddHom (polyRed red) 1 q₂ = P.equation m) :
    LiftedLineEquations red L := by
  let split := coordinateSplit P.i P.j ℓ m P.i_ne_j hℓi hℓj hmi hmj hℓm
  let B : Matrix (Fin 2) (Fin 2) R :=
    (Matrix.of ![linearFormCoefficients q₁, linearFormCoefficients q₂]).submatrix id
      (split ∘ Sum.inr)
  have h₁ : red ∘ linearFormCoefficients q₁ = linearFormCoefficients (P.equation ℓ) :=
    (linearFormCoefficients_reduce red q₁).symm.trans (congrArg linearFormCoefficients hq₁)
  have h₂ : red ∘ linearFormCoefficients q₂ = linearFormCoefficients (P.equation m) :=
    (linearFormCoefficients_reduce red q₂).symm.trans (congrArg linearFormCoefficients hq₂)
  have hB : B.map red = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (red ∘ linearFormCoefficients q₁) ℓ = 1
      rw [h₁]
      simp [linearFormCoefficients, P.equation_coeff_of_ne_pivots ℓ ℓ hℓi hℓj]
    · change (red ∘ linearFormCoefficients q₁) m = 0
      rw [h₁]
      simp [linearFormCoefficients, P.equation_coeff_of_ne_pivots ℓ m hmi hmj, hℓm]
    · change (red ∘ linearFormCoefficients q₂) ℓ = 0
      rw [h₂]
      simp [linearFormCoefficients, P.equation_coeff_of_ne_pivots m ℓ hℓi hℓj, hℓm.symm]
    · change (red ∘ linearFormCoefficients q₂) m = 1
      rw [h₂]
      simp [linearFormCoefficients, P.equation_coeff_of_ne_pivots m m hmi hmj]
  let E : LineFormPair R :=
    ⟨q₁, q₂, split, LineFrame.isUnit_matrix_of_map_eq_one red B hB⟩
  have heval (s t : K) :
      ((q₁ : Poly R).eval₂ red (L.atCoords s t) = 0 ∧
        (q₂ : Poly R).eval₂ red (L.atCoords s t) = 0) := by
    rw [eval₂_linearForm_eq_dotProduct, h₁, eval₂_linearForm_eq_dotProduct, h₂]
    constructor
    · have h := P.equation_eval₂_atCoords ℓ s t
      rw [eval₂_linearForm_eq_dotProduct] at h
      exact h
    · have h := P.equation_eval₂_atCoords m s t
      rw [eval₂_linearForm_eq_dotProduct] at h
      exact h
  refine ⟨E, LineFrame.hasRebase_of_independent_columns P.independent_of_unitMinor ?_ ?_⟩
  · obtain ⟨s, t, h⟩ := (E.eval₂_eq_zero_iff red (L.atCoords 1 0)).mp (heval 1 0)
    exact ⟨s, t, by simpa [LineFrame.atCoords] using h.symm⟩
  · obtain ⟨s, t, h⟩ := (E.eval₂_eq_zero_iff red (L.atCoords 0 1)).mp (heval 0 1)
    exact ⟨s, t, by simpa [LineFrame.atCoords] using h.symm⟩

end LineFrame.UnitMinor
end HartshorneC
