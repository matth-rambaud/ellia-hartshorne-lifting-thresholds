module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Tactic

@[expose] public section

namespace HartshorneC.WittCurve

variable {R : Type*} [CommRing R]

/-- The dot product of two rows with four coordinates. -/
def dot (f g : Fin 4 → R) : R := f 0 * g 0 + f 1 * g 1 + f 2 * g 2 + f 3 * g 3

/-- The signed two by two minor in the indicated columns. -/
def minor (f u : Fin 4 → R) (i j : Fin 4) : R := f i * u j - f j * u i

/-- The complementary-minor identities, with the six signs written in
characteristic-independent form. -/
structure ComplementaryMinors (f df g dg : Fin 4 → R) (ρ : R) : Prop where
  minor01 : minor g dg 0 1 = ρ * minor f df 2 3
  minor02 : minor g dg 0 2 = -(ρ * minor f df 1 3)
  minor03 : minor g dg 0 3 = ρ * minor f df 1 2
  minor12 : minor g dg 1 2 = ρ * minor f df 0 3
  minor13 : minor g dg 1 3 = -(ρ * minor f df 0 2)
  minor23 : minor g dg 2 3 = ρ * minor f df 0 1

private theorem pivotFirst (f df g : Fin 4 → R)
    (hf : dot f g = 0) (hdf : dot df g = 0) :
    minor f df 0 1 * g 0 = minor f df 1 2 * g 2 + minor f df 1 3 * g 3 := by
  unfold dot at hf hdf
  unfold minor
  linear_combination df 1 * hf - f 1 * hdf

private theorem pivotSecond (f df g : Fin 4 → R)
    (hf : dot f g = 0) (hdf : dot df g = 0) :
    minor f df 0 1 * g 1 = -(minor f df 0 2 * g 2) - minor f df 0 3 * g 3 := by
  unfold dot at hf hdf
  unfold minor
  linear_combination f 0 * hdf - df 0 * hf

/-- If the first two columns are a unit pivot, the annihilator's two by two
minors are uniquely proportional to the complementary minors of the rows.
Relabeling the columns makes this apply on any unit-minor chart. -/
theorem existsUnique_complementaryMinors (f df g dg : Fin 4 → R)
    (hfg : dot f g = 0) (hdfg : dot df g = 0)
    (hfdg : dot f dg = 0) (hdfdg : dot df dg = 0)
    (hu : IsUnit (minor f df 0 1)) :
    ∃! ρ, ComplementaryMinors f df g dg ρ := by
  let P := minor f df
  let Q := minor g dg
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp hu
  have hinv' : inv * P 0 1 = 1 := by simpa [P, mul_comm] using hinv
  have cancel {x y : R} (h : P 0 1 * x = P 0 1 * y) : x = y := by
    simpa only [← mul_assoc, hinv', one_mul] using congrArg (fun z => inv * z) h
  have hg0 : P 0 1 * g 0 = P 1 2 * g 2 + P 1 3 * g 3 := pivotFirst f df g hfg hdfg
  have hg1 : P 0 1 * g 1 = -(P 0 2 * g 2) - P 0 3 * g 3 := pivotSecond f df g hfg hdfg
  have hdg0 : P 0 1 * dg 0 = P 1 2 * dg 2 + P 1 3 * dg 3 := pivotFirst f df dg hfdg hdfdg
  have hdg1 : P 0 1 * dg 1 = -(P 0 2 * dg 2) - P 0 3 * dg 3 := pivotSecond f df dg hfdg hdfdg
  have h01 : P 0 1 * Q 0 1 = P 2 3 * Q 2 3 := by
    apply cancel
    calc
      _ = (P 0 1 * g 0) * (P 0 1 * dg 1) - (P 0 1 * g 1) * (P 0 1 * dg 0) := by
        dsimp only [Q, minor]
        ring
      _ = _ := by
        rw [hg0, hg1, hdg0, hdg1]
        dsimp only [P, Q, minor]
        ring
  have h02 : P 0 1 * Q 0 2 = -(P 1 3 * Q 2 3) := by
    dsimp only [Q, minor]
    linear_combination dg 2 * hg0 - g 2 * hdg0
  have h03 : P 0 1 * Q 0 3 = P 1 2 * Q 2 3 := by
    dsimp only [Q, minor]
    linear_combination dg 3 * hg0 - g 3 * hdg0
  have h12 : P 0 1 * Q 1 2 = P 0 3 * Q 2 3 := by
    dsimp only [Q, minor]
    linear_combination dg 2 * hg1 - g 2 * hdg1
  have h13 : P 0 1 * Q 1 3 = -(P 0 2 * Q 2 3) := by
    dsimp only [Q, minor]
    linear_combination dg 3 * hg1 - g 3 * hdg1
  let ρ := inv * Q 2 3
  have hρ : P 0 1 * ρ = Q 2 3 := by
    change P 0 1 * (inv * Q 2 3) = Q 2 3
    rw [← mul_assoc, mul_comm (P 0 1), hinv', one_mul]
  refine ⟨ρ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change Q 0 1 = ρ * P 2 3
    apply cancel
    rw [h01, ← mul_assoc, hρ, mul_comm]
  · change Q 0 2 = -(ρ * P 1 3)
    apply cancel
    rw [h02, mul_neg, ← mul_assoc, hρ, mul_comm (Q 2 3)]
  · change Q 0 3 = ρ * P 1 2
    apply cancel
    rw [h03, ← mul_assoc, hρ, mul_comm]
  · change Q 1 2 = ρ * P 0 3
    apply cancel
    rw [h12, ← mul_assoc, hρ, mul_comm]
  · change Q 1 3 = -(ρ * P 0 2)
    apply cancel
    rw [h13, mul_neg, ← mul_assoc, hρ, mul_comm (Q 2 3)]
  · simpa only [mul_comm] using hρ.symm
  · intro r hr
    apply cancel
    rw [hρ, mul_comm, ← hr.minor23]

#print axioms existsUnique_complementaryMinors

end HartshorneC.WittCurve
