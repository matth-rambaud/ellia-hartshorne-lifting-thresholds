module

public import HartshorneC.DivisorWittQuadratic
public import Mathlib.RingTheory.Nilpotent.Lemmas

@[expose] public section

namespace HartshorneC.WittCurve

variable {R : Type*} [CommRing R]

/-- The rescaling of a row under a change of frame. -/
def scaleRow (x : R) (f : Fin 4 → R) : Fin 4 → R := fun i => x * f i

/-- Product-rule terms involving the derivative of the rescaling disappear
from the two by two minors. -/
theorem minor_scale_and_change_derivative (D DZ : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (σ x : R) (hD : ∀ r, DZ r = σ * D r) (f : Fin 4 → R) (i j : Fin 4) :
    minor (scaleRow x f) (dRow DZ (scaleRow x f)) i j = x ^ 2 * σ * minor f (dRow D f) i j := by
  simp only [minor, scaleRow, dRow, hD, leibniz]
  ring

section characteristicTwo

variable [CharP R 2]

/-- The complementary scalar under the frame change and the change of
parameter. Here `lamInv` and `jacInv` represent the two local inverses. -/
theorem complementaryMinors_change (D DZ : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (lam lamInv jacInv ρ : R) (hLam : lam * lamInv = 1)
    (hD : ∀ r, DZ r = jacInv * D r) (f g : Fin 4 → R)
    (hc : ComplementaryMinors f (dRow D f) g (dRow D g) ρ) :
    ComplementaryMinors
      (scaleRow lamInv f) (dRow DZ (scaleRow lamInv f))
      (scaleRow (lam * jacInv) g) (dRow DZ (scaleRow (lam * jacInv) g))
      (lam ^ 4 * jacInv ^ 2 * ρ) := by
  have hscale : (lam * jacInv) ^ 2 * jacInv * ρ =
      (lam ^ 4 * jacInv ^ 2 * ρ) * (lamInv ^ 2 * jacInv) := by
    calc
      _ = ((lam ^ 2 * jacInv ^ 3) * ρ) * (lam * lamInv) ^ 2 := by rw [hLam]; ring
      _ = _ := by ring
  have hp (i j k l : Fin 4) (h : minor g (dRow D g) i j = ρ * minor f (dRow D f) k l) :
      minor (scaleRow (lam * jacInv) g) (dRow DZ (scaleRow (lam * jacInv) g)) i j =
        (lam ^ 4 * jacInv ^ 2 * ρ) * minor (scaleRow lamInv f) (dRow DZ (scaleRow lamInv f)) k l := by
    rw [minor_scale_and_change_derivative D DZ leibniz jacInv _ hD,
      minor_scale_and_change_derivative D DZ leibniz jacInv _ hD, h,
      ← mul_assoc, hscale, mul_assoc]
  constructor
  · exact hp 0 1 2 3 hc.minor01
  · simpa only [neg_eq_self_of_charTwo] using
      hp 0 2 1 3 (by simpa only [neg_eq_self_of_charTwo] using hc.minor02)
  · exact hp 0 3 1 2 hc.minor03
  · exact hp 1 2 0 3 hc.minor12
  · simpa only [neg_eq_self_of_charTwo] using
      hp 1 3 0 2 (by simpa only [neg_eq_self_of_charTwo] using hc.minor13)
  · exact hp 2 3 0 1 hc.minor23

omit [CharP R 2] in
/-- The coefficient of the quadratic differential scales by the square of
the inverse Jacobian. This calculation is characteristic-independent. -/
theorem quadratic_scale (lam lamInv jacInv ρ : R) (hLam : lam * lamInv = 1)
    (f g : Fin 4 → R) :
    quadratic (scaleRow lamInv f) (scaleRow (lam * jacInv) g) (lam ^ 4 * jacInv ^ 2 * ρ) =
      jacInv ^ 2 * quadratic f g ρ := by
  have h (x y : R) : (lamInv * x) * ((lam * jacInv) * y) = jacInv * (x * y) := by
    calc
      _ = (lam * lamInv) * (jacInv * (x * y)) := by ring
      _ = _ := by rw [hLam, one_mul]
  calc
    _ = jacInv ^ 2 * pairSum (fun i => f i * g i) +
          ((lam * lamInv) ^ 4) * (jacInv ^ 2 * ρ * rowProduct f) := by
      simp only [quadratic, scaleRow, h, pairSum, rowProduct]
      ring
    _ = _ := by rw [hLam, one_pow, one_mul, quadratic]; ring

variable (D : R →+ R) (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
include leibniz

/-- The change of parameter in the squared coefficient of the derivative. -/
theorem quadratic_derivative_transition (DZ : R →+ R)
    (jac jacInv qz qZ hz hZ : R) (hJac : jac * jacInv = 1)
    (hD : ∀ r, DZ r = jacInv * D r) (hq : qz = jac ^ 2 * qZ)
    (hHz : D qz = hz ^ 2) (hHZ : DZ qZ = hZ ^ 2) : hz ^ 2 = jac ^ 3 * hZ ^ 2 := by
  have hDqZ : D qZ = jac * hZ ^ 2 := by
    rw [← hHZ, hD, ← mul_assoc, hJac, one_mul]
  rw [← hHz, hq, leibniz, map_sq_of_charTwo D leibniz, zero_mul, zero_add, hDqZ]
  ring

/-- The Jacobian of the parameter change is the determinant of the
square-root transition matrix, squared and divided by the frame square. -/
theorem jacobian_sq_transition (z Z lam c d e u jac : R)
    (hz : D z = 1) (hZ : D Z = jac)
    (hLam : lam = c ^ 2 + z * d ^ 2) (hLamZ : lam * Z = e ^ 2 + z * u ^ 2) :
    lam ^ 2 * jac = (c * u + d * e) ^ 2 := by
  have hDlam : D lam = d ^ 2 := by
    simp only [hLam, map_add, map_sq_of_charTwo D leibniz, leibniz, hz,
      one_mul, mul_zero, add_zero, zero_add]
  have hDlamZ : d ^ 2 * Z + lam * jac = u ^ 2 := by
    have h := congrArg D hLamZ
    simpa only [leibniz, hDlam, hZ, map_add, map_sq_of_charTwo D leibniz, hz,
      one_mul, mul_zero, add_zero, zero_add] using h
  calc
    _ = lam * u ^ 2 - d ^ 2 * (lam * Z) := by linear_combination lam * hDlamZ
    _ = _ := by
      rw [hLamZ, sub_eq_add_of_charTwo, hLam, add_sq_of_charTwo]
      have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
      linear_combination (z * d ^ 2 * u ^ 2) * htwo

omit leibniz in
/-- The numerator identity that makes the local square roots a coboundary. -/
theorem square_root_numerator (z Z lam c d e u : R)
    (hLam : lam = c ^ 2 + z * d ^ 2) (hLamZ : lam * Z = e ^ 2 + z * u ^ 2) :
    z * (c * u + d * e) ^ 2 + lam ^ 2 * Z = (c * e + d * u * z) ^ 2 := by
  calc
    _ = z * (c * u + d * e) ^ 2 + lam * (lam * Z) := by ring
    _ = _ := by
      rw [hLamZ, hLam, add_sq_of_charTwo, add_sq_of_charTwo]
      have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
      linear_combination (z * (c ^ 2 * u ^ 2 + d ^ 2 * e ^ 2)) * htwo

omit leibniz in
theorem eq_of_square_eq_of_charTwo [IsReduced R] {a b : R} (h : a ^ 2 = b ^ 2) : a = b := by
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  refine ⟨2, ?_⟩
  rw [sub_eq_add_of_charTwo, add_sq_of_charTwo, h]
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rw [← two_mul, htwo, zero_mul]

/-- Recover both terms in a square decomposition from the local parameter. -/
theorem square_decomposition_unique [IsReduced R] (z a b ap bp : R) (hz : D z = 1)
    (h : a ^ 2 + z * b ^ 2 = ap ^ 2 + z * bp ^ 2) : a = ap ∧ b = bp := by
  have hb : b ^ 2 = bp ^ 2 := by
    have h' := congrArg D h
    simpa only [map_add, leibniz, map_sq_of_charTwo D leibniz, hz, one_mul, mul_zero,
      add_zero, zero_add] using h'
  have ha : a ^ 2 = ap ^ 2 := by linear_combination h - z * hb
  exact ⟨eq_of_square_eq_of_charTwo ha, eq_of_square_eq_of_charTwo hb⟩

/-- A square-zero parameter derivative whose constants are squares gives a
unique square decomposition of every function. -/
theorem existsUnique_square_decomposition [IsReduced R]
    (squareZero : ∀ r, D (D r) = 0)
    (closed_squares : ∀ r, D r = 0 → ∃ s, r = s ^ 2)
    (z r : R) (hz : D z = 1) : ∃! ab : R × R, r = ab.1 ^ 2 + z * ab.2 ^ 2 := by
  obtain ⟨b, hb⟩ := closed_squares (D r) (squareZero r)
  have hh : D (r + z * D r) = 0 := by
    have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
    rw [map_add, leibniz, hz, squareZero, one_mul, mul_zero, add_zero, ← two_mul, htwo, zero_mul]
  obtain ⟨a, ha⟩ := closed_squares (r + z * D r) hh
  have hr : r = a ^ 2 + z * b ^ 2 := by
    have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
    linear_combination ha + z * hb - (z * D r) * htwo
  refine ⟨(a, b), hr, ?_⟩
  rintro ⟨ap, bp⟩ hp
  obtain ⟨hA, hB⟩ := square_decomposition_unique D leibniz z ap bp a b hz (hp.symm.trans hr)
  simp only [hA, hB]

/-- Comparison of the two square-root rows on an overlap. -/
theorem square_decomposition_change [IsReduced R] (z Z lam c d e u a b ap bp : R)
    (hz : D z = 1) (hLam : lam = c ^ 2 + z * d ^ 2) (hLamZ : lam * Z = e ^ 2 + z * u ^ 2)
    (hf : a ^ 2 + z * b ^ 2 = lam * (ap ^ 2 + Z * bp ^ 2)) :
    a = c * ap + e * bp ∧ b = d * ap + u * bp := by
  apply square_decomposition_unique D leibniz z a b _ _ hz
  rw [hf]
  simp only [add_sq_of_charTwo, mul_pow]
  linear_combination ap ^ 2 * hLam + bp ^ 2 * hLamZ

omit leibniz in
/-- The local primitive differences, with their denominator cleared. -/
theorem quadratic_primitives_change [IsReduced R]
    (z Z lam c d e u jac Az AZ hz hZ : R)
    (hLam : lam = c ^ 2 + z * d ^ 2) (hLamZ : lam * Z = e ^ 2 + z * u ^ 2)
    (hJac : lam ^ 2 * jac = (c * u + d * e) ^ 2)
    (hq : Az ^ 2 + z * hz ^ 2 = jac ^ 2 * (AZ ^ 2 + Z * hZ ^ 2))
    (hH : hz ^ 2 = jac ^ 3 * hZ ^ 2) :
    (c * u + d * e) * (Az + jac * AZ) = (c * e + d * u * z) * hz := by
  apply eq_of_square_eq_of_charTwo
  have hsum : Az ^ 2 + jac ^ 2 * AZ ^ 2 = z * hz ^ 2 + jac ^ 2 * Z * hZ ^ 2 := by
    have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
    linear_combination hq + (jac ^ 2 * AZ ^ 2 - z * hz ^ 2) * htwo
  have hfactor : (c * u + d * e) ^ 2 * (jac ^ 2 * Z * hZ ^ 2) = (lam ^ 2 * Z) * hz ^ 2 := by
    rw [← hJac, hH]
    ring
  calc
    _ = (c * u + d * e) ^ 2 * (Az ^ 2 + jac ^ 2 * AZ ^ 2) := by
      have hsumSq : (Az + jac * AZ) ^ 2 = Az ^ 2 + jac ^ 2 * AZ ^ 2 := by
        rw [add_sq_of_charTwo, mul_pow]
      rw [mul_pow, hsumSq]
    _ = (z * (c * u + d * e) ^ 2 + lam ^ 2 * Z) * hz ^ 2 := by
      rw [hsum, mul_add, hfactor]
      ring
    _ = _ := by rw [square_root_numerator z Z lam c d e u hLam hLamZ, mul_pow]

end characteristicTwo

#print axioms complementaryMinors_change
#print axioms jacobian_sq_transition
#print axioms quadratic_primitives_change

end HartshorneC.WittCurve
