module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# The two normalizations of the Legendre differential

The two partials of a smooth plane equation generate the unit ideal.
The resulting Bézout equations define a regular differential in terms of
the two coordinate differentials even at the zeroes of either partial.
-/

@[expose] public noncomputable section

namespace HartshorneC.DivisorLegendre

section Bezout

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- A pair of coefficients generating the unit ideal detects equality of vectors. -/
theorem eq_of_jacobian_smul {a b : A} (h : Ideal.span {a, b} = ⊤)
    {u v : M} (ha : a • u = a • v) (hb : b • u = b • v) : u = v := by
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp (show (1 : A) ∈ Ideal.span {a, b} by rw [h]; trivial)
  calc
    u = s • (a • u) + t • (b • u) := by rw [smul_smul, smul_smul, ← add_smul, hst, one_smul]
    _ = s • (a • v) + t • (b • v) := by rw [ha, hb]
    _ = v := by rw [smul_smul, smul_smul, ← add_smul, hst, one_smul]

/-- If `a dx + b dy = 0` and `(a,b)=1`, there is a unique differential
with `b ω = dx` and `a ω = -dy`. -/
theorem existsUnique_jacobian_differential {a b : A} (h : Ideal.span {a, b} = ⊤)
    {dx dy : M} (hd : a • dx + b • dy = 0) :
    ∃! w : M, b • w = dx ∧ a • w = -dy := by
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp (show (1 : A) ∈ Ideal.span {a, b} by rw [h]; trivial)
  refine ⟨t • dx - s • dy, ⟨?_, ?_⟩, ?_⟩
  · calc
      b • (t • dx - s • dy) = (s * a + t * b) • dx - s • (a • dx + b • dy) := by module
      _ = dx := by simp [hst, hd]
  · calc
      a • (t • dx - s • dy) = t • (a • dx + b • dy) - (s * a + t * b) • dy := by module
      _ = -dy := by simp [hst, hd]
  · intro w hw
    apply eq_of_jacobian_smul h
    · exact hw.2.trans (by
        calc
          -dy = t • (a • dx + b • dy) - (s * a + t * b) • dy := by simp [hst, hd]
          _ = a • (t • dx - s • dy) := by module)
    · exact hw.1.trans (by
        calc
          dx = (s * a + t * b) • dx - s • (a • dx + b • dy) := by simp [hst, hd]
          _ = b • (t • dx - s • dy) := by module)

/-- Normalization on the chart `z = 1`. Here `q` is the derivative of
the cubic in the affine coordinate and `y` is the coordinate satisfying
the quadratic equation. -/
theorem existsUnique_affine_differential {q y : A}
    (h : Ideal.span {-q, 2 * y} = ⊤)
    {dx dy : M} (hd : (-q) • dx + (2 * y) • dy = 0) :
    ∃! w : M, y • w = dx ∧ q • w = (2 : A) • dy := by
  obtain ⟨w, hw, -⟩ := existsUnique_jacobian_differential h hd
  have hw₁ : y • ((2 : A) • w) = dx := by
    calc
      y • ((2 : A) • w) = (2 * y) • w := by module
      _ = dx := hw.1
  have hw₂ : q • ((2 : A) • w) = (2 : A) • dy := by
    have hq : q • w = dy := by simpa [neg_smul] using congrArg Neg.neg hw.2
    calc
      q • ((2 : A) • w) = (2 : A) • (q • w) := by module
      _ = (2 : A) • dy := by rw [hq]
  refine ⟨(2 : A) • w, ⟨hw₁, hw₂⟩, ?_⟩
  intro v hv
  apply eq_of_jacobian_smul h
  · rw [neg_smul, neg_smul, hv.2, hw₂]
  · rw [← smul_smul, ← smul_smul, hv.1, hw₁]

end Bezout

section Overlap

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M]

/-- On the overlap, the differential (dx/y) from `z = 1` is
`du - (u / z) dz` in the coordinates `x = u / z` and `y = 1 / z`
of the chart `y = 1`. This calculation uses the derivation product rule. -/
theorem differential_change_affine_chart (D : Derivation R A M) {u z v : A}
    (hv : z * v = 1) : z • D (u * v) = D u - (u * v) • D z := by
  have hz : z • D v = -(v • D z) := by
    have h := D.leibniz z v
    rw [hv, D.map_one_eq_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  calc
    z • D (u * v) = (z * v) • D u + u • (z • D v) := by rw [D.leibniz]; module
    _ = D u - (u * v) • D z := by rw [hv, one_smul, hz, smul_neg, smul_smul, sub_eq_add_neg]

/-- The projective cubic relation converts the overlap expression into
the normalization on the chart `y = 1`. -/
theorem infinity_normalization_on_overlap {a b u z v : A} {du dz : M}
    (h : Ideal.span {a, b} = ⊤) (hv : z * v = 1)
    (he : u * a + z * b = -(2 * z)) (hd : a • du + b • dz = 0)
    {w : M} (hwa : a • w = (2 : A) • dz) (hwb : b • w = -(2 : A) • du) :
    du - (u * v) • dz = w := by
  have hab : u * v * a + b = -(2 : A) := by
    linear_combination v * he - (b + 2) * hv
  have hd' : b • dz = -(a • du) := eq_neg_of_add_eq_zero_right hd
  apply eq_of_jacobian_smul h
  · rw [hwa]
    calc
      a • (du - (u * v) • dz) = (a • du + b • dz) - (u * v * a + b) • dz := by module
      _ = (2 : A) • dz := by simp [hd, hab]
  · rw [hwb]
    calc
      b • (du - (u * v) • dz) = b • du - (u * v) • (b • dz) := by module
      _ = (u * v * a + b) • du := by rw [hd']; module
      _ = -(2 : A) • du := by rw [hab]

end Overlap

#print axioms existsUnique_affine_differential
#print axioms differential_change_affine_chart
#print axioms infinity_normalization_on_overlap

end HartshorneC.DivisorLegendre
