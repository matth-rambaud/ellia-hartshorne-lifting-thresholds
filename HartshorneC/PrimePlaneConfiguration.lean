module

public import HartshorneC.PrimePlaneMoore
public import HartshorneC.PrimePlaneLabels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Embed the marked cyclic two-row grid in the cubic-field arrangement. -/

@[expose] public noncomputable section

open scoped Matrix

namespace HartshorneC.PrimePlane

variable {p : ℕ} [Fact p.Prime]

abbrev primeMap (p : ℕ) [Fact p.Prime] : ZMod p →+* CubicField p :=
  algebraMap _ _

abbrev CubicBasis (p : ℕ) [Fact p.Prime] := Module.Basis (Fin 3) (ZMod p) (CubicField p)

theorem pointRep_primeMap (i : PrimePoint p) :
    primeMap p ∘ pointRep (RingHom.id _) i = pointRep (primeMap p) i := by
  simpa only [pointRep, RingHom.comp_id] using map_standard_point (primeMap p) (RingHom.id _) i

theorem lineRep_primeMap (i : PrimeLine p) :
    primeMap p ∘ lineRep (RingHom.id _) i = lineRep (primeMap p) i := by
  simpa only [lineRep, RingHom.comp_id] using map_standard_line (primeMap p) (RingHom.id _) i

/-- The cubic element corresponding to a marked point. -/
def pointElement (b : CubicBasis p) (i : PrimePoint p) : CubicField p :=
  basisElement b (pointRep (RingHom.id _) i)

/-- The cubic element corresponding to a marked covector, using the trace-dual basis. -/
def lineElement (b : CubicBasis p) (i : PrimeLine p) : CubicField p :=
  basisElement b.traceDual (lineRep (RingHom.id _) i)

theorem pointElement_ne_zero (b : CubicBasis p) (i : PrimePoint p) : pointElement b i ≠ 0 :=
  basisElement_ne_zero b (pointRep_ne_zero (RingHom.id _) i)

theorem lineElement_ne_zero (b : CubicBasis p) (i : PrimeLine p) : lineElement b i ≠ 0 :=
  basisElement_ne_zero b.traceDual (lineRep_ne_zero (RingHom.id _) i)

def pointLabel (b : CubicBasis p) (i : PrimePoint p) : NormOne p (CubicField p) :=
  coordinate (pointElement b i) (pointElement_ne_zero b i)

def covectorLabel (b : CubicBasis p) (i : PrimeLine p) : NormOne p (CubicField p) :=
  coordinate (lineElement b i) (lineElement_ne_zero b i)

/-- Equal norm-one coordinates give proportional homogeneous representatives. -/
theorem eq_smul_of_coordinate_basisElement_eq (b : CubicBasis p)
    {v w : Fin 3 → ZMod p} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : coordinate (basisElement b v) (basisElement_ne_zero b hv) =
      coordinate (basisElement b w) (basisElement_ne_zero b hw)) :
    primeMap p ∘ v = (basisElement b v / basisElement b w) • (primeMap p ∘ w) := by
  apply Matrix.mulVec_injective_of_det_ne_zero (moore_det_unit b).ne_zero
  rw [Matrix.mulVec_smul, moore_mulVec, moore_mulVec,
    frobeniusVector_coordinate _ (basisElement_ne_zero b hv),
    frobeniusVector_coordinate _ (basisElement_ne_zero b hw), h, smul_smul,
    div_mul_cancel₀ _ (basisElement_ne_zero b hw)]

theorem pointLabel_injective (b : CubicBasis p) : Function.Injective (pointLabel b) := by
  intro i j h
  have hv : pointRep (primeMap p) i =
      (pointElement b i / pointElement b j) • pointRep (primeMap p) j := by
    rw [← pointRep_primeMap i, ← pointRep_primeMap j]
    exact eq_smul_of_coordinate_basisElement_eq b
      (v := pointRep (RingHom.id _) i) (w := pointRep (RingHom.id _) j)
      (pointRep_ne_zero (RingHom.id _) i) (pointRep_ne_zero (RingHom.id _) j) h
  exact pointRep_eq_of_smul (primeMap p) (primeMap p).injective (i := i) (j := j) hv

theorem covectorLabel_injective (b : CubicBasis p) :
    Function.Injective (covectorLabel b) := by
  intro i j h
  have hv : lineRep (primeMap p) i =
      (lineElement b i / lineElement b j) • lineRep (primeMap p) j := by
    rw [← lineRep_primeMap i, ← lineRep_primeMap j]
    exact eq_smul_of_coordinate_basisElement_eq b.traceDual
      (v := lineRep (RingHom.id _) i) (w := lineRep (RingHom.id _) j)
      (lineRep_ne_zero (RingHom.id _) i) (lineRep_ne_zero (RingHom.id _) j) h
  exact lineRep_eq_of_smul (primeMap p) (primeMap p).injective (i := i) (j := j) hv

/-- The affine chart uses the cyclically permuted Moore coordinates. -/
def markedChart (b : CubicBasis p) :
    AffinePointChart (pointRep (primeMap p)) where
  matrix := moore b
  det_unit := moore_det_unit b
  x := fun i => pointLabel b i
  y := fun i => endpoint (pointLabel b i)
  x_injective := fun _ _ h => pointLabel_injective b (Subtype.ext h)
  y_injective := endpoint_injective.comp (pointLabel_injective b)
  scale := pointElement b
  scale_ne_zero := pointElement_ne_zero b
  coordinates i := by
    rw [← pointRep_primeMap, moore_mulVec]
    exact frobeniusVector_coordinate (pointElement b i) (pointElement_ne_zero b i)

/-- The marked affine line has equation `y = -u x / u^(p+1) - 1 / u^(p+1)`. -/
def markedAffineGrid (b : CubicBasis p) : AffinePrimeGrid (primeMap p) := by
  let u (i : PrimeLine p) : CubicField p := covectorLabel b i
  let s (i : PrimeLine p) := endpoint (covectorLabel b i)
  let w := lineElement b
  refine {
    chart := markedChart b
    slope := fun i => -u i / s i
    intercept := fun i => -1 / s i
    slope_ne_zero := fun i => div_ne_zero (neg_ne_zero.mpr (covectorLabel b i).ne_zero)
      (endpoint_ne_zero (covectorLabel b i))
    lineScale := fun i => Units.mk0 (w i * s i)
      (mul_ne_zero (lineElement_ne_zero b i) (endpoint_ne_zero (covectorLabel b i)))
    line_coordinates := ?_ }
  intro i
  change lineRep (primeMap p) i ᵥ* (moore b)⁻¹ =
    (w i * s i) • ![-(-u i / s i), 1, -(-1 / s i)]
  rw [← lineRep_primeMap, ← traceDual_vecMul_moore b, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (moore_det_unit b), Matrix.vecMul_one]
  change frobeniusVector (w i) = (w i * s i) • ![-(-u i / s i), 1, -(-1 / s i)]
  rw [frobeniusVector_coordinate (w i) (lineElement_ne_zero b i)]
  have hs : s i ≠ 0 := endpoint_ne_zero (covectorLabel b i)
  funext j
  fin_cases j
  · change w i * u i = w i * s i * -(-u i / s i)
    field_simp [hs]
  · change w i * s i = w i * s i * 1
    rw [mul_one]
  · change w i * 1 = w i * s i * -(-1 / s i)
    field_simp [hs]

theorem markedAffineGrid_scale_slope (b : CubicBasis p) (i : PrimeLine p) :
    endpoint (covectorLabel b i) * (markedAffineGrid b).slope i =
      -(covectorLabel b i : CubicField p) := by
  change endpoint (covectorLabel b i) * (-(covectorLabel b i : CubicField p) /
    endpoint (covectorLabel b i)) = _
  rw [mul_comm, div_mul_cancel₀ _ (endpoint_ne_zero (covectorLabel b i))]

theorem markedAffineGrid_scale_intercept (b : CubicBasis p) (i : PrimeLine p) :
    endpoint (covectorLabel b i) * (markedAffineGrid b).intercept i = -1 := by
  change endpoint (covectorLabel b i) * (-1 / endpoint (covectorLabel b i)) = _
  rw [mul_comm, div_mul_cancel₀ _ (endpoint_ne_zero (covectorLabel b i))]

/-- The marked configuration cut out of the cubic-field arrangement. -/
def markedConfiguration (b : CubicBasis p) : Configuration (primeMap p) where
  toAffinePrimeGrid := markedAffineGrid b
  scale := endpoint ∘ covectorLabel b
  scale_ne := fun i => endpoint_ne_zero (covectorLabel b i)
  scale_inj := endpoint_injective.comp (covectorLabel_injective b)
  diagonal_inj := by
    intro i j h
    change endpoint (covectorLabel b i) * (markedAffineGrid b).slope i =
      endpoint (covectorLabel b j) * (markedAffineGrid b).slope j at h
    rw [markedAffineGrid_scale_slope, markedAffineGrid_scale_slope] at h
    exact covectorLabel_injective b (Subtype.ext (neg_injective h))

/-- The marked joins inject into the first family of the large arrangement. -/
def leftMark (b : CubicBasis p) : Option (PrimePoint p) ↪ LeftLabel p (CubicField p) :=
  Function.Embedding.optionMap ⟨pointLabel b, pointLabel_injective b⟩

/-- The marked axes and graphs inject into the second family. -/
def rightMark (b : CubicBasis p) : Bool ⊕ PrimeLine p ↪ RightLabel p (CubicField p) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) ⟨covectorLabel b, covectorLabel_injective b⟩

theorem markedConfiguration_leftLine (b : CubicBasis p) (i : Option (PrimePoint p)) :
    (markedConfiguration b).leftLine i = leftLine (leftMark b i) := by
  cases i <;> rfl

theorem markedConfiguration_rightLine (b : CubicBasis p) (i : Bool ⊕ PrimeLine p) :
    (markedConfiguration b).rightLine i = rightLine (rightMark b i) := by
  rcases i with (b' | i)
  · cases b' <;> rfl
  · change LineFrame.graph (endpoint (covectorLabel b i) * (markedAffineGrid b).slope i)
      (endpoint (covectorLabel b i) * (markedAffineGrid b).intercept i) 0
      (endpoint (covectorLabel b i)) = _
    rw [markedAffineGrid_scale_slope, markedAffineGrid_scale_intercept]
    rfl

theorem marked_edge_iff (b : CubicBasis p) (i : Option (PrimePoint p)) (j : Bool ⊕ PrimeLine p) :
    edge (leftMark b i) (rightMark b j) ↔ Configuration.edge (primeMap p) i j := by
  rw [← crosses_iff_edge, ← markedConfiguration_leftLine, ← markedConfiguration_rightLine,
    (markedConfiguration b).crosses_iff_edge]

#print axioms markedConfiguration
#print axioms markedConfiguration_leftLine
#print axioms markedConfiguration_rightLine
#print axioms marked_edge_iff

end HartshorneC.PrimePlane
