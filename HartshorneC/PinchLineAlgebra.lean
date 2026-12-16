module

public import HartshorneC.LineFrames
public import HartshorneC.PinchTwistReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open MvPolynomial
open scoped Matrix

namespace HartshorneC

/-- The grading of the polynomial coordinate ring of the projective line. -/
abbrev lineGrading (R : Type) [CommRing R] := homogeneousSubmodule (Fin 2) R

namespace LineFrame

variable {R : Type} [CommRing R]

/-- The signed coordinate minor on two rows of the frame. -/
def coordMinor (L : LineFrame R) (i j : Fin 4) : R :=
  L.first i * L.second j - L.first j * L.second i

/-- A pair of rows on which a line frame has an invertible determinant. -/
structure UnitMinor (L : LineFrame R) where
  i : Fin 4
  j : Fin 4
  isUnit_det : IsUnit (L.coordMinor i j)

/-- A projective coordinate restricted along a parametrized line. -/
def coordImage (L : LineFrame R) (i : Fin 4) : MvPolynomial (Fin 2) R :=
  C (L.first i) * X 0 + C (L.second i) * X 1

theorem coordImage_homogeneous (L : LineFrame R) (i : Fin 4) :
    (L.coordImage i).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

/-- Substitution of the two-coordinate parametrization for the four variables. -/
def lineGradedMap (L : LineFrame R) : grading R →+*ᵍ lineGrading R where
  toRingHom := eval₂Hom C L.coordImage
  map_mem {d q} hq := by
    have hh := ((mem_homogeneousSubmodule d q).mp hq).eval₂ C L.coordImage
      (isHomogeneous_C (Fin 2)) L.coordImage_homogeneous
    apply (mem_homogeneousSubmodule d _).mpr
    change (eval₂ C L.coordImage q).IsHomogeneous d
    simpa only [one_mul] using hh

@[simp] theorem lineGradedMap_C (L : LineFrame R) (a : R) :
    L.lineGradedMap (C a) = C a :=
  eval₂Hom_C _ _ _

@[simp] theorem lineGradedMap_X (L : LineFrame R) (i : Fin 4) :
    L.lineGradedMap (X i) = L.coordImage i :=
  eval₂Hom_X' _ _ _

namespace UnitMinor

variable {L : LineFrame R}

/-- The first coordinate of the line, recovered as a linear form in the pivot coordinates. -/
def firstForm (P : UnitMinor L) : grading R 1 :=
  ⟨C (↑P.isUnit_det.unit⁻¹ : R) * (C (L.second P.j) * X P.i - C (L.second P.i) * X P.j),
    (mem_homogeneousSubmodule 1 _).mpr
      (((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)).C_mul _)⟩

/-- The second coordinate of the line, recovered as a linear form in the pivot coordinates. -/
def secondForm (P : UnitMinor L) : grading R 1 :=
  ⟨C (↑P.isUnit_det.unit⁻¹ : R) * (C (L.first P.i) * X P.j - C (L.first P.j) * X P.i),
    (mem_homogeneousSubmodule 1 _).mpr
      (((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)).C_mul _)⟩

@[simp] theorem lineGradedMap_firstForm (P : UnitMinor L) :
    L.lineGradedMap (P.firstForm : Poly R) = X 0 := by
  have h : (↑P.isUnit_det.unit⁻¹ : R) * L.coordMinor P.i P.j = 1 := P.isUnit_det.unit.inv_val
  change L.lineGradedMap
    (C (↑P.isUnit_det.unit⁻¹ : R) * (C (L.second P.j) * X P.i - C (L.second P.i) * X P.j)) = _
  simp only [map_mul, map_sub, lineGradedMap_C, lineGradedMap_X]
  have hdet : C (L.second P.j) * L.coordImage P.i - C (L.second P.i) * L.coordImage P.j =
      C (L.coordMinor P.i P.j) * X 0 := by
    simp only [coordMinor, coordImage, map_sub, map_mul]
    ring
  rw [hdet, ← mul_assoc, ← map_mul, h, map_one, one_mul]

@[simp] theorem lineGradedMap_secondForm (P : UnitMinor L) :
    L.lineGradedMap (P.secondForm : Poly R) = X 1 := by
  have h : (↑P.isUnit_det.unit⁻¹ : R) * L.coordMinor P.i P.j = 1 := P.isUnit_det.unit.inv_val
  change L.lineGradedMap
    (C (↑P.isUnit_det.unit⁻¹ : R) * (C (L.first P.i) * X P.j - C (L.first P.j) * X P.i)) = _
  simp only [map_mul, map_sub, lineGradedMap_C, lineGradedMap_X]
  have hdet : C (L.first P.i) * L.coordImage P.j - C (L.first P.j) * L.coordImage P.i =
      C (L.coordMinor P.i P.j) * X 1 := by
    simp only [coordMinor, coordImage, map_sub, map_mul]
    ring
  rw [hdet, ← mul_assoc, ← map_mul, h, map_one, one_mul]

/-- The nonpivot coordinate equation obtained by eliminating the two parameters. -/
def equation (P : UnitMinor L) (ℓ : Fin 4) : grading R 1 :=
  ⟨X ℓ - C (L.first ℓ) * (P.firstForm : Poly R) -
    C (L.second ℓ) * (P.secondForm : Poly R),
    (mem_homogeneousSubmodule 1 _).mpr
      (((isHomogeneous_X _ _).sub
        (((mem_homogeneousSubmodule 1 _).mp P.firstForm.property).C_mul _)).sub
        (((mem_homogeneousSubmodule 1 _).mp P.secondForm.property).C_mul _))⟩

@[simp] theorem lineGradedMap_equation (P : UnitMinor L) (ℓ : Fin 4) :
    L.lineGradedMap (P.equation ℓ : Poly R) = 0 := by
  change L.lineGradedMap (X ℓ - C (L.first ℓ) * (P.firstForm : Poly R) -
    C (L.second ℓ) * (P.secondForm : Poly R)) = 0
  simp only [map_sub, map_mul, lineGradedMap_C, lineGradedMap_X,
    lineGradedMap_firstForm, lineGradedMap_secondForm, coordImage]
  ring

/-- An invertible coordinate minor makes the graded polynomial map surjective. -/
theorem lineGradedMap_surjective (P : UnitMinor L) :
    Function.Surjective (L.lineGradedMap : Poly R → MvPolynomial (Fin 2) R) := by
  let g : MvPolynomial (Fin 2) R →+* Poly R :=
    eval₂Hom C ![(P.firstForm : Poly R), (P.secondForm : Poly R)]
  have he : L.lineGradedMap.toRingHom.comp g = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g]
    · intro i
      fin_cases i <;> simp [g, eval₂Hom_X']
  intro q
  exact ⟨g q, DFunLike.congr_fun he q⟩

/-- In a nontrivial coefficient ring, the two pivot rows are distinct. -/
theorem i_ne_j [Nontrivial R] (P : UnitMinor L) : P.i ≠ P.j := by
  intro h
  exact P.isUnit_det.ne_zero (by simp [coordMinor, h])

/-- There are two distinct rows outside the pivot. -/
theorem exists_nonpivot_pair (P : UnitMinor L) :
    ∃ ℓ m : Fin 4, ℓ ≠ P.i ∧ ℓ ≠ P.j ∧ m ≠ P.i ∧ m ≠ P.j ∧ ℓ ≠ m := by
  have h : ∀ i j : Fin 4,
      ∃ ℓ m : Fin 4, ℓ ≠ i ∧ ℓ ≠ j ∧ m ≠ i ∧ m ≠ j ∧ ℓ ≠ m := by decide
  exact h P.i P.j

/-- The two nonpivot columns of the corresponding two equations form the
identity matrix. -/
theorem equation_coeff_of_ne_pivots (P : UnitMinor L) (ℓ m : Fin 4)
    (hi : m ≠ P.i) (hj : m ≠ P.j) :
    (P.equation ℓ : Poly R).coeff (Finsupp.single m 1) = if ℓ = m then 1 else 0 := by
  simp [equation, firstForm, secondForm, AddMonoidAlgebra.coeff_sub, coeff_X,
    Finsupp.single_left_inj one_ne_zero, Ne.symm hi, Ne.symm hj]

end UnitMinor

/-- Every independent frame over a field has an invertible coordinate minor. -/
theorem nonempty_unitMinor_of_independent {K : Type} [Field K] (L : LineFrame K)
    (hL : L.independent) : Nonempty L.UnitMinor := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, L.first i ≠ 0 := by
    by_contra h
    have hz : L.first = 0 := by
      funext i
      exact of_not_not fun hi => h ⟨i, hi⟩
    have hzero : L.atCoords 1 0 = 0 := by simp [atCoords, hz]
    exact one_ne_zero (hL 1 0 hzero).1
  by_contra h
  have hminor (j : Fin 4) : L.coordMinor i j = 0 :=
    of_not_not fun hne => h ⟨⟨i, j, isUnit_iff_ne_zero.mpr hne⟩⟩
  have hzero : L.atCoords (-L.second i) (L.first i) = 0 := by
    funext j
    change (-L.second i) * L.first j + L.first i * L.second j = 0
    calc
      _ = L.coordMinor i j := by unfold coordMinor; ring
      _ = 0 := hminor j
  exact hi (hL _ _ hzero).2

end LineFrame
end HartshorneC
