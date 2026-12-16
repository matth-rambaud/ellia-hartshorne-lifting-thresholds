module

public import HartshorneC.LineFrames
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

@[expose] public section

namespace HartshorneC.LineFrame

open scoped Matrix

variable {R K : Type*}

/-- The two columns of the line frame, as a rectangular matrix. -/
def matrix (A : LineFrame R) : Matrix (Fin 4) (Fin 2) R :=
  (Matrix.of ![A.first, A.second]).transpose

/-- View the two columns of a rectangular matrix as a line frame. -/
def ofMatrix (M : Matrix (Fin 4) (Fin 2) R) : LineFrame R :=
  ⟨M.col 0, M.col 1⟩

@[simp] theorem matrix_apply_zero (A : LineFrame R) (i : Fin 4) : A.matrix i 0 = A.first i := rfl
@[simp] theorem matrix_apply_one (A : LineFrame R) (i : Fin 4) : A.matrix i 1 = A.second i := rfl

@[simp] theorem matrix_ofMatrix (M : Matrix (Fin 4) (Fin 2) R) : (ofMatrix M).matrix = M := by
  ext i j
  fin_cases j <;> rfl

@[simp] theorem ofMatrix_matrix (A : LineFrame R) : ofMatrix A.matrix = A := rfl

variable [CommRing R]

section Maps

variable [CommRing K]

/-- Apply a coefficient homomorphism to a line frame. -/
def map (f : R →+* K) (A : LineFrame R) : LineFrame K :=
  ⟨f ∘ A.first, f ∘ A.second⟩

@[simp] theorem map_first_apply (f : R →+* K) (A : LineFrame R) (i : Fin 4) :
    (A.map f).first i = f (A.first i) := rfl

@[simp] theorem map_second_apply (f : R →+* K) (A : LineFrame R) (i : Fin 4) :
    (A.map f).second i = f (A.second i) := rfl

@[simp] theorem matrix_map (f : R →+* K) (A : LineFrame R) :
    (A.map f).matrix = A.matrix.map f := by
  ext i j
  fin_cases j <;> rfl

@[simp] theorem map_ofMatrix (f : R →+* K) (M : Matrix (Fin 4) (Fin 2) R) :
    (ofMatrix M).map f = ofMatrix (M.map f) := rfl

@[simp] theorem map_axisU (f : R →+* K) : (axisU (R := R)).map f = axisU := by
  simp only [map, axisU, LineFrame.mk.injEq]
  constructor <;> funext i <;> fin_cases i <;> simp

@[simp] theorem map_axisV (f : R →+* K) : (axisV (R := R)).map f = axisV := by
  simp only [map, axisV, LineFrame.mk.injEq]
  constructor <;> funext i <;> fin_cases i <;> simp

@[simp] theorem map_star (f : R →+* K) : (star (R := R)).map f = star := by
  simp only [map, star, LineFrame.mk.injEq]
  constructor <;> funext i <;> fin_cases i <;> simp

@[simp] theorem map_join (f : R →+* K) (x y : R) : (join x y).map f = join (f x) (f y) := by
  simp only [map, join, LineFrame.mk.injEq]
  constructor <;> funext i <;> fin_cases i <;> simp

@[simp] theorem map_graph (f : R →+* K) (c d l g : R) :
    (graph c d l g).map f = graph (f c) (f d) (f l) (f g) := by
  simp only [map, graph, LineFrame.mk.injEq]
  constructor <;> funext i <;> fin_cases i <;> simp

end Maps

/-- Apply an ambient coordinate matrix to both columns. -/
def transform (M : Matrix (Fin 4) (Fin 4) R) (A : LineFrame R) : LineFrame R :=
  ofMatrix (M * A.matrix)

/-- Change the two basis columns of a frame by a right matrix. -/
def rebase (A : LineFrame R) (Q : Matrix (Fin 2) (Fin 2) R) : LineFrame R :=
  ofMatrix (A.matrix * Q)

@[simp] theorem matrix_transform (M : Matrix (Fin 4) (Fin 4) R) (A : LineFrame R) :
    (A.transform M).matrix = M * A.matrix := matrix_ofMatrix _

@[simp] theorem matrix_rebase (A : LineFrame R) (Q : Matrix (Fin 2) (Fin 2) R) :
    (A.rebase Q).matrix = A.matrix * Q := matrix_ofMatrix _

@[simp] theorem map_transform [CommRing K] (f : R →+* K) (M : Matrix (Fin 4) (Fin 4) R)
    (A : LineFrame R) : (A.transform M).map f = (A.map f).transform (M.map f) := by
  simp [transform, Matrix.map_mul]

@[simp] theorem map_rebase [CommRing K] (f : R →+* K) (A : LineFrame R) (Q : Matrix (Fin 2) (Fin 2) R) :
    (A.rebase Q).map f = (A.map f).rebase (Q.map f) := by
  simp [rebase, Matrix.map_mul]

@[simp] theorem transform_one (A : LineFrame R) : A.transform 1 = A := by simp [transform]
@[simp] theorem rebase_one (A : LineFrame R) : A.rebase 1 = A := by simp [rebase]

theorem transform_rebase (M : Matrix (Fin 4) (Fin 4) R)
    (A : LineFrame R) (Q : Matrix (Fin 2) (Fin 2) R) :
    (A.rebase Q).transform M = (A.transform M).rebase Q := by
  simp [transform, rebase, Matrix.mul_assoc]

theorem rebase_rebase (A : LineFrame R) (Q T : Matrix (Fin 2) (Fin 2) R) :
    (A.rebase Q).rebase T = A.rebase (Q * T) := by
  simp [rebase, Matrix.mul_assoc]

/-- Frames for the same line related by an invertible right matrix. -/
def HasRebase (A B : LineFrame R) : Prop :=
  ∃ Q : Matrix (Fin 2) (Fin 2) R, IsUnit Q ∧ A.rebase Q = B

theorem HasRebase.refl (A : LineFrame R) : HasRebase A A := ⟨1, isUnit_one, rebase_one A⟩

theorem HasRebase.symm {A B : LineFrame R} (h : HasRebase A B) : HasRebase B A := by
  obtain ⟨Q, hQ, rfl⟩ := h
  refine ⟨Q⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr hQ, ?_⟩
  rw [rebase_rebase, Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ),
    rebase_one]

theorem HasRebase.trans {A B C : LineFrame R} (h : HasRebase A B) (h' : HasRebase B C) :
    HasRebase A C := by
  obtain ⟨Q, hQ, rfl⟩ := h
  obtain ⟨T, hT, rfl⟩ := h'
  exact ⟨Q * T, hQ.mul hT, (rebase_rebase A Q T).symm⟩

theorem HasRebase.transform {A B : LineFrame R} (h : HasRebase A B)
    (M : Matrix (Fin 4) (Fin 4) R) : HasRebase (A.transform M) (B.transform M) := by
  obtain ⟨Q, hQ, rfl⟩ := h
  exact ⟨Q, hQ, (transform_rebase M A Q).symm⟩

theorem matrix_apply_coords (A : LineFrame R) (v : Fin 2 → R) :
    A.matrix *ᵥ v = A.atCoords (v 0) (v 1) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, atCoords, mul_comm]

theorem crosses_iff_matrix {A B : LineFrame R} :
    A.crosses B ↔ ∃ z w : Fin 2 → R,
      (IsUnit (z 0) ∨ IsUnit (z 1)) ∧ A.matrix *ᵥ z = B.matrix *ᵥ w := by
  constructor
  · rintro ⟨s, t, u, v, hst, h⟩
    exact ⟨![s, t], ![u, v], hst, by simpa [matrix_apply_coords] using h⟩
  · rintro ⟨z, w, hz, h⟩
    exact ⟨z 0, z 1, w 0, w 1, hz, by simpa [matrix_apply_coords] using h⟩

theorem crosses_transform_iff {M : Matrix (Fin 4) (Fin 4) R} (hM : IsUnit M)
    (A B : LineFrame R) : (A.transform M).crosses (B.transform M) ↔ A.crosses B := by
  simp only [crosses_iff_matrix, matrix_transform, ← Matrix.mulVec_mulVec]
  have hi := Matrix.mulVec_injective_of_isUnit hM
  exact ⟨fun ⟨z, w, hz, h⟩ => ⟨z, w, hz, hi h⟩,
    fun ⟨z, w, hz, h⟩ => ⟨z, w, hz, congrArg _ h⟩⟩

theorem isUnit_matrix_of_map_isUnit [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (red : R →+* K) [IsLocalHom red] (M : Matrix n n R) (h : IsUnit (M.map red)) :
    IsUnit M := by
  apply (Matrix.isUnit_iff_isUnit_det M).mpr
  apply (isUnit_map_iff red _).mp
  rw [red.map_det]
  exact (Matrix.isUnit_iff_isUnit_det (M.map red)).mp h

/-- A square matrix reducing to the identity along a local map is invertible. -/
theorem isUnit_matrix_of_map_eq_one [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (red : R →+* K) [IsLocalHom red] (M : Matrix n n R) (h : M.map red = 1) :
    IsUnit M :=
  isUnit_matrix_of_map_isUnit red M (h.symm ▸ isUnit_one)

theorem matrix_inverse_map_eq_one [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (red : R →+* K) (M : Matrix n n R) (hM : IsUnit M) (h : M.map red = 1) :
    M⁻¹.map red = 1 := by
  have H := congrArg (fun N : Matrix n n R => N.map red)
    (Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM))
  simpa [Matrix.map_mul, h] using H

section Local

variable [Field K] (red : R →+* K) [IsLocalHom red]

private theorem primitive_iff_reduction_nonzero (z : Fin 2 → R) :
    (IsUnit (z 0) ∨ IsUnit (z 1)) ↔ red ∘ z ≠ 0 := by
  have hz : red ∘ z = 0 ↔ red (z 0) = 0 ∧ red (z 1) = 0 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  rw [← isUnit_map_iff red (z 0), ← isUnit_map_iff red (z 1)]
  classical
  simp only [isUnit_iff_ne_zero, ne_eq, hz, not_and_or]

omit [IsLocalHom red] in
private theorem map_mulVec (M : Matrix (Fin 2) (Fin 2) R) (z : Fin 2 → R) :
    red ∘ (M *ᵥ z) = M.map red *ᵥ (red ∘ z) := by
  funext i
  exact red.map_mulVec M z i

include red in
private theorem rebase_primitive_iff (Q : Matrix (Fin 2) (Fin 2) R) (hQ : IsUnit Q)
    (z : Fin 2 → R) :
    (IsUnit ((Q *ᵥ z) 0) ∨ IsUnit ((Q *ᵥ z) 1)) ↔ (IsUnit (z 0) ∨ IsUnit (z 1)) := by
  rw [primitive_iff_reduction_nonzero red, primitive_iff_reduction_nonzero red, map_mulVec]
  have hmap : IsUnit (Q.map red) := hQ.map (red.mapMatrix)
  have hi := Matrix.mulVec_injective_of_isUnit hmap
  exact ⟨fun hn hzero => hn (by rw [hzero, Matrix.mulVec_zero]),
    fun hn hzero => hn (hi (hzero.trans (Matrix.mulVec_zero _).symm))⟩

include red in
/-- Changing either basis preserves the primitive crossing condition over a local base. -/
theorem HasRebase.crosses_iff {A A' B B' : LineFrame R}
    (hA : HasRebase A A') (hB : HasRebase B B') : A'.crosses B' ↔ A.crosses B := by
  obtain ⟨Q, hQ, rfl⟩ := hA
  obtain ⟨T, hT, rfl⟩ := hB
  simp only [crosses_iff_matrix, matrix_rebase, ← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨z, w, hz, h⟩
    exact ⟨Q *ᵥ z, T *ᵥ w, (rebase_primitive_iff red Q hQ z).mpr hz, h⟩
  · rintro ⟨z, w, hz, h⟩
    obtain ⟨z', hz'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hQ z
    obtain ⟨w', hw'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hT w
    refine ⟨z', w', (rebase_primitive_iff red Q hQ z').mp (by rwa [hz']), ?_⟩
    · rwa [hz', hw']

/-- Lift a change of basis through a surjective local map, such as a residue map. -/
theorem exists_rebase_lift (surj : Function.Surjective red) {A : LineFrame R} {B : LineFrame K}
    (h : (A.map red).HasRebase B) :
    ∃ A' : LineFrame R, A.HasRebase A' ∧ A'.map red = B := by
  obtain ⟨Q, hQ, hB⟩ := h
  choose preimage hpreimage using surj
  let T : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => preimage (Q i j)
  have hT : T.map red = Q := by
    ext i j
    exact hpreimage (Q i j)
  refine ⟨A.rebase T, ⟨T, isUnit_matrix_of_map_isUnit red T (hT.symm ▸ hQ), rfl⟩, ?_⟩
  simpa [hT] using hB

end Local

/-- Over a field, two independent columns lying in a line frame are another
basis of that frame. -/
theorem hasRebase_of_independent_columns {F : Type*} [Field F] {A B : LineFrame F}
    (hB : B.independent)
    (h₁ : ∃ s t, B.first = A.atCoords s t)
    (h₂ : ∃ s t, B.second = A.atCoords s t) : A.HasRebase B := by
  obtain ⟨s, t, hs⟩ := h₁
  obtain ⟨u, v, hu⟩ := h₂
  let Q : Matrix (Fin 2) (Fin 2) F := !![s, u; t, v]
  have hQ : A.matrix * Q = B.matrix := by
    ext i j
    fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hs, hu, atCoords, mul_comm]
  have hinj : Function.Injective Q.mulVec := by
    intro a b hab
    have hzero : Q *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have h : B.matrix *ᵥ (a - b) = 0 := by
      rw [← hQ, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
    rw [matrix_apply_coords] at h
    obtain ⟨h0, h1⟩ := hB _ _ h
    funext j
    fin_cases j
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  exact ⟨Q, Matrix.mulVec_injective_iff_isUnit.mp hinj, by simp [rebase, hQ]⟩

end HartshorneC.LineFrame
