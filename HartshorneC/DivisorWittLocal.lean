module

public import HartshorneC.DivisorWittOverlap
public import HartshorneC.DivisorWittPivot

@[expose] public section

namespace HartshorneC.WittCurve

variable {R : Type*} [CommRing R] [CharP R 2] [IsReduced R]

omit [IsReduced R] in
/-- Differentiating a square decomposition extracts its second squared term. -/
theorem derivative_of_square_decomposition (D : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (z a b : R) (hz : D z = 1) : D (a ^ 2 + z * b ^ 2) = b ^ 2 := by
  simp only [map_add, leibniz, map_sq_of_charTwo D leibniz, hz, one_mul,
    mul_zero, add_zero, zero_add]

omit [IsReduced R] in
/-- The parameter derivatives on an overlap are related by the inverse
Jacobian, recovered here from the square decompositions. -/
theorem parameter_derivative_change (D DZ : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (leibnizZ : ∀ x y, DZ (x * y) = DZ x * y + x * DZ y)
    (z Z : R) (hz : D z = 1) (hZ : DZ Z = 1)
    (hdecomp : ∀ r : R, ∃ a b : R, r = a ^ 2 + z * b ^ 2) :
    D Z * DZ z = 1 ∧ ∀ r, DZ r = DZ z * D r := by
  have hchange (r : R) : DZ r = DZ z * D r := by
    obtain ⟨a, b, hr⟩ := hdecomp r
    rw [hr, derivative_of_square_decomposition D leibniz z a b hz]
    simp only [map_add, leibnizZ, map_sq_of_charTwo DZ leibnizZ, mul_zero, add_zero, zero_add]
  refine ⟨?_, hchange⟩
  rw [mul_comm, ← hchange, hZ]

/-- A parameter chart supplies the complementary scalar and its regular
local primitive from the four section decompositions and the annihilator
conditions. -/
theorem exists_local_quadratic_primitive (D : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (squareZero : ∀ r, D (D r) = 0)
    (closed_squares : ∀ r, D r = 0 → ∃ s, r = s ^ 2)
    (z : R) (f g a b : Fin 4 → R) (hz : D z = 1)
    (hf : ∀ i, f i = a i ^ 2 + z * b i ^ 2)
    (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (i j : Fin 4) (hij : i ≠ j) (hu : IsUnit (minor f (dRow D f) i j)) :
    ∃ ρ Az, ComplementaryMinors f (dRow D f) g (dRow D g) ρ ∧
      quadratic f g ρ = Az ^ 2 + z * rootContraction g a b ^ 2 := by
  obtain ⟨ρ, hc, hDq⟩ := exists_quadratic_derivative_of_unit_pair D leibniz squareZero
    z f g a b hz hf hfg hdfg i j hij hu
  obtain ⟨⟨Az, h⟩, he, _⟩ := existsUnique_square_decomposition D leibniz squareZero
    closed_squares z (quadratic f g ρ) hz
  change quadratic f g ρ = Az ^ 2 + z * h ^ 2 at he
  have hDq' : D (quadratic f g ρ) = h ^ 2 := by
    rw [he, derivative_of_square_decomposition D leibniz z Az h hz]
  exact ⟨ρ, Az, hc, by rw [he, ← hDq, hDq']⟩

variable {A : Type*} [CommRing A]

/-- For two parameter charts, the quadratic primitives pair with the
actual overlap discrepancy. The square-root change, the derivative
transition, the uniform frame errors and the divided differences are
constructed from the indicated local data. -/
theorem overlap_pairing_from_local_primitives
    {red : A →+* R} (hred : ExactReductionByTwo red)
    (D DZ : R →+ R) (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (lam z Z c d e u : A) (a b ap bp : Fin 4 → A) (f g : Fin 4 → R)
    (lamInv jacInv ρ ρZ Az AZ hZ : R)
    (hz : D (red z) = 1) (hFrame : red lam * lamInv = 1)
    (hJac : D (red Z) * jacInv = 1) (hDZ : ∀ r, DZ r = jacInv * D r)
    (hLam : red lam = red c ^ 2 + red z * red d ^ 2)
    (hLamZ : red lam * red Z = red e ^ 2 + red z * red u ^ 2)
    (hf : ∀ i, f i = red (a i) ^ 2 + red z * red (b i) ^ 2)
    (hfZ : ∀ i, scaleRow lamInv f i = red (ap i) ^ 2 + red Z * red (bp i) ^ 2)
    (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (hc : ComplementaryMinors f (dRow D f) g (dRow D g) ρ)
    (hcZ : ComplementaryMinors (scaleRow lamInv f) (dRow DZ (scaleRow lamInv f))
      (scaleRow (red lam * jacInv) g) (dRow DZ (scaleRow (red lam * jacInv) g)) ρZ)
    (hq : quadratic f g ρ = Az ^ 2 + red z * rootContraction g (red ∘ a) (red ∘ b) ^ 2)
    (hqZ : quadratic (scaleRow lamInv f) (scaleRow (red lam * jacInv) g) ρZ =
      AZ ^ 2 + red Z * hZ ^ 2)
    (i j : Fin 4) (hij : i ≠ j) (hu : IsUnit (minor f (dRow D f) i j)) :
    ∃ divided : Fin 4 → A,
      (∀ i, ((a i) ^ 2 + z * (b i) ^ 2) - lam * ((ap i) ^ 2 + Z * (bp i) ^ 2) =
        2 * divided i) ∧ dot g (red ∘ divided) = Az + D (red Z) * AZ := by
  let jac := D (red Z)
  have hFrameUnit : IsUnit (red lam) := isUnit_iff_exists_inv.mpr ⟨lamInv, hFrame⟩
  have hJacUnit : IsUnit jac := isUnit_iff_exists_inv.mpr ⟨jacInv, hJac⟩
  have hrows (i : Fin 4) : red (a i) ^ 2 + red z * red (b i) ^ 2 =
      red lam * (red (ap i) ^ 2 + red Z * red (bp i) ^ 2) := by
    rw [← hf i, ← hfZ i, scaleRow, ← mul_assoc, hFrame, one_mul]
  have hroots (i : Fin 4) :
      red (a i) = red c * red (ap i) + red e * red (bp i) ∧
      red (b i) = red d * red (ap i) + red u * red (bp i) :=
    square_decomposition_change D leibniz (red z) (red Z) (red lam)
      (red c) (red d) (red e) (red u) _ _ _ _ hz hLam hLamZ (hrows i)
  have ha := fun i => (hroots i).1
  have hb := fun i => (hroots i).2
  obtain ⟨divided, hdiv⟩ := hred.exists_divided_differences lam z Z c d e u a b ap bp hLam hLamZ ha hb
  obtain ⟨hga, hgb⟩ := annihilates_square_rows D leibniz (red z) f g (red ∘ a) (red ∘ b) hz hf hfg hdfg
  let q := quadratic f g ρ
  let qZ := quadratic (scaleRow lamInv f) (scaleRow (red lam * jacInv) g) ρZ
  let h0 := rootContraction g (red ∘ a) (red ∘ b)
  have hqTrans : q = jac ^ 2 * qZ :=
    quadratic_transition_of_complementary D DZ leibniz (red lam) lamInv jac jacInv ρ ρZ
      hFrame hJac hDZ f g hc hcZ i j hij hu
  have hqTrans' : Az ^ 2 + red z * h0 ^ 2 = jac ^ 2 * (AZ ^ 2 + red Z * hZ ^ 2) := by
    simpa only [q, qZ, h0, hq, hqZ] using hqTrans
  have hleibnizZ (x y : R) : DZ (x * y) = DZ x * y + x * DZ y := by
    simp only [hDZ, leibniz]
    ring
  have hzZ : DZ (red Z) = 1 := by
    rw [hDZ, mul_comm, hJac]
  have hDq : D q = h0 ^ 2 := by
    change D (quadratic f g ρ) = _
    rw [hq, derivative_of_square_decomposition D leibniz (red z) Az _ hz]
  have hDZq : DZ qZ = hZ ^ 2 := by
    change DZ (quadratic (scaleRow lamInv f) (scaleRow (red lam * jacInv) g) ρZ) = _
    rw [hqZ, derivative_of_square_decomposition DZ hleibnizZ (red Z) AZ hZ hzZ]
  have hH := quadratic_derivative_transition D leibniz DZ jac jacInv q qZ h0 hZ hJac hDZ hqTrans hDq hDZq
  have hJacSq := jacobian_sq_transition D leibniz (red z) (red Z) (red lam) (red c) (red d)
    (red e) (red u) jac hz rfl hLam hLamZ
  exact ⟨divided, hdiv, divided_overlap_eq_primitive_difference hred lam z Z c d e u a b ap bp divided g
    jac Az AZ hZ hLam hLamZ hFrameUnit hJacUnit hJacSq ha hb hga hgb hdiv hqTrans' hH⟩

#print axioms exists_local_quadratic_primitive
#print axioms overlap_pairing_from_local_primitives

end HartshorneC.WittCurve
