module

public import HartshorneC.IncidenceAdapted
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace HartshorneC

open scoped Matrix

/-- Two linear equations in four coordinates, with the two coordinate pairs
ordered so that the last pair can be solved from the first. -/
structure LineEquations (R : Type*) [CommRing R] where
  coefficients : Matrix (Fin 2) (Fin 4) R
  columns : Fin 2 ⊕ Fin 2 ≃ Fin 4
  nonpivot_unit : IsUnit (coefficients.submatrix id (columns ∘ Sum.inr))

namespace LineEquations

variable {R S : Type*} [CommRing R] [CommRing S]

def pivotBlock (E : LineEquations R) : Matrix (Fin 2) (Fin 2) R :=
  E.coefficients.submatrix id (E.columns ∘ Sum.inl)

def nonpivotBlock (E : LineEquations R) : Matrix (Fin 2) (Fin 2) R :=
  E.coefficients.submatrix id (E.columns ∘ Sum.inr)

/-- The two free coordinates of a vector. -/
def pivotCoords (E : LineEquations R) (v : Fin 4 → S) : Fin 2 → S :=
  v ∘ E.columns ∘ Sum.inl

private def nonpivotCoords (E : LineEquations R) (v : Fin 4 → S) : Fin 2 → S :=
  v ∘ E.columns ∘ Sum.inr

private theorem coefficients_blocks (E : LineEquations R) :
    E.coefficients.submatrix id E.columns = Matrix.fromCols E.pivotBlock E.nonpivotBlock := by
  ext i j
  cases j <;> rfl

private theorem mulVec_blocks (E : LineEquations R) (v : Fin 4 → R) :
    E.coefficients *ᵥ v = E.pivotBlock *ᵥ E.pivotCoords v +
      E.nonpivotBlock *ᵥ E.nonpivotCoords v := by
  have h := Matrix.submatrix_mulVec_equiv E.coefficients (v ∘ E.columns) id E.columns
  rw [E.coefficients_blocks, Matrix.fromCols_mulVec] at h
  have hv : (v ∘ E.columns) ∘ E.columns.symm = v := by
    funext j
    simp
  rw [hv, Function.comp_id] at h
  exact h.symm

/-- Coefficient base change preserves invertibility of the nonpivot block. -/
def map (f : R →+* S) (E : LineEquations R) : LineEquations S where
  coefficients := E.coefficients.map f
  columns := E.columns
  nonpivot_unit := E.nonpivot_unit.map f.mapMatrix

/-- The two nonpivot coordinates as linear functions of the free coordinates. -/
def correction (E : LineEquations R) : Matrix (Fin 2) (Fin 2) R :=
  -(E.nonpivotBlock⁻¹ * E.pivotBlock)

/-- The kernel parametrization obtained by solving for the nonpivot coordinates. -/
def frame (E : LineEquations R) : LineFrame R :=
  LineFrame.ofMatrix ((Matrix.fromRows 1 E.correction).submatrix E.columns.symm id)

private theorem coefficients_mul_frame (E : LineEquations R) :
    E.coefficients * E.frame.matrix = 0 := by
  have hInv := Matrix.mul_nonsing_inv E.nonpivotBlock
    ((Matrix.isUnit_iff_isUnit_det E.nonpivotBlock).mp E.nonpivot_unit)
  rw [frame, LineFrame.matrix_ofMatrix, ← Matrix.submatrix_id_mul_right, E.coefficients_blocks,
    Matrix.submatrix_id_id, Matrix.fromCols_mul_fromRows, correction, Matrix.mul_neg, ← Matrix.mul_assoc,
    hInv, Matrix.one_mul, Matrix.mul_one, add_neg_cancel]

private theorem mapped_frame_pivots (E : LineEquations R) (f : R →+* S)
    (u : Fin 2 → S) : E.pivotCoords ((E.frame.map f).matrix *ᵥ u) = u := by
  rw [LineFrame.matrix_map, frame, LineFrame.matrix_ofMatrix]
  funext i
  have hRows : (((Matrix.fromRows 1 E.correction).submatrix E.columns.symm id).map f).row
      (E.columns (.inl i)) = (1 : Matrix (Fin 2) (Fin 2) S).row i := by
    funext j
    simp [Matrix.row, Matrix.one_apply]
  change (((Matrix.fromRows 1 E.correction).submatrix E.columns.symm id).map f).row
      (E.columns (.inl i)) ⬝ᵥ u = u i
  rw [hRows]
  exact congrFun (Matrix.one_mulVec u) i

private theorem mapped_frame_in_kernel (E : LineEquations R) (f : R →+* S)
    (u : Fin 2 → S) : E.coefficients.map f *ᵥ ((E.frame.map f).matrix *ᵥ u) = 0 := by
  have h : E.coefficients.map f * E.frame.matrix.map f = 0 := by
    rw [← Matrix.map_mul, E.coefficients_mul_frame]
    ext i j
    simp
  rw [Matrix.mulVec_mulVec, LineFrame.matrix_map]
  rw [h, Matrix.zero_mulVec]

private theorem eq_of_kernel_of_pivots (E : LineEquations R) {v w : Fin 4 → R}
    (hv : E.coefficients *ᵥ v = 0) (hw : E.coefficients *ᵥ w = 0)
    (hp : E.pivotCoords v = E.pivotCoords w) : v = w := by
  rw [E.mulVec_blocks v, hp] at hv
  rw [E.mulVec_blocks w] at hw
  have hNonpivot := Matrix.mulVec_injective_of_isUnit (A := E.nonpivotBlock) E.nonpivot_unit
    (add_left_cancel (hv.trans hw.symm))
  funext j
  obtain ⟨i, rfl⟩ := E.columns.surjective j
  cases i with
  | inl i => exact congrFun hp i
  | inr i => exact congrFun hNonpivot i

/-- Pointwise solution of the two equations after any change of coefficients.
The two pivot coordinates are exactly the frame parameters. -/
theorem eq_atCoords_of_map_mulVec_eq_zero (E : LineEquations R) (f : R →+* S)
    (v : Fin 4 → S) (hv : E.coefficients.map f *ᵥ v = 0) :
    (E.frame.map f).atCoords (v (E.columns (.inl 0))) (v (E.columns (.inl 1))) = v := by
  let u := E.pivotCoords v
  change (E.frame.map f).atCoords (u 0) (u 1) = v
  rw [← LineFrame.matrix_apply_coords]
  exact (E.map f).eq_of_kernel_of_pivots (E.mapped_frame_in_kernel f u) hv
    (E.mapped_frame_pivots f u)

/-- The span of the two frame columns is exactly the kernel after arbitrary base change. -/
theorem map_mulVec_eq_zero_iff (E : LineEquations R) (f : R →+* S) (v : Fin 4 → S) :
    E.coefficients.map f *ᵥ v = 0 ↔
      ∃ s t : S, (E.frame.map f).atCoords s t = v := by
  constructor
  · intro h
    exact ⟨_, _, E.eq_atCoords_of_map_mulVec_eq_zero f v h⟩
  · rintro ⟨s, t, rfl⟩
    have h := LineFrame.matrix_apply_coords (E.frame.map f) ![s, t]
    change (E.frame.map f).matrix *ᵥ ![s, t] = (E.frame.map f).atCoords s t at h
    rw [← h]
    exact E.mapped_frame_in_kernel f ![s, t]

/-- Over a local ring, a primitive vector in a two-column frame has
at least one unit frame coordinate. -/
theorem _root_.HartshorneC.LineFrame.primitive_coords [IsLocalRing S]
    {L : LineFrame S} {s t : S}
    (h : ∃ i, IsUnit (L.atCoords s t i)) : IsUnit s ∨ IsUnit t := by
  obtain ⟨i, hi⟩ := h
  by_contra! h
  have hs : s * L.first i ∈ nonunits S :=
    fun hu => h.1 (isUnit_of_mul_isUnit_left hu)
  have ht : t * L.second i ∈ nonunits S :=
    fun hu => h.2 (isUnit_of_mul_isUnit_left hu)
  exact IsLocalRing.nonunits_add hs ht hi

/-- A primitive common-kernel vector gives a primitive crossing, also over
local coefficient algebras of the original ring. -/
theorem mapped_crosses_of_common_kernel [IsLocalRing S] (E E' : LineEquations R)
    (f : R →+* S) (v : Fin 4 → S) (hv : ∃ i, IsUnit (v i))
    (hE : E.coefficients.map f *ᵥ v = 0) (hE' : E'.coefficients.map f *ᵥ v = 0) :
    (E.frame.map f).crosses (E'.frame.map f) := by
  obtain ⟨s, t, h⟩ := (E.map_mulVec_eq_zero_iff f v).mp hE
  obtain ⟨u, w, h'⟩ := (E'.map_mulVec_eq_zero_iff f v).mp hE'
  exact ⟨s, t, u, w, LineFrame.primitive_coords (h.symm ▸ hv), h.trans h'.symm⟩

end LineEquations
end HartshorneC
