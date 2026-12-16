module

public import HartshorneC.DivisorWittCarry
public import HartshorneC.DivisorWittParameter

@[expose] public section

namespace HartshorneC.WittCurve

variable {R : Type*} [CommRing R] [CharP R 2]

/-- The Euler and tangent equations annihilate both square rows of the
original decomposition. -/
theorem annihilates_square_rows (D : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (z : R) (f g a b : Fin 4 → R) (hz : D z = 1)
    (hf : ∀ i, f i = a i ^ 2 + z * b i ^ 2)
    (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0) :
    dot g (squareRow a) = 0 ∧ dot g (squareRow b) = 0 := by
  have hdf : dRow D f = squareRow b := by
    funext i
    simp only [dRow, squareRow, hf, map_add, leibniz, map_sq_of_charTwo D leibniz, hz,
      one_mul, mul_zero, add_zero, zero_add]
  have hb : dot g (squareRow b) = 0 := by rw [← hdf, dot_comm, hdfg]
  refine ⟨?_, hb⟩
  simp only [dot, hf] at hfg
  simp only [dot, squareRow] at hb ⊢
  linear_combination hfg - z * hb

/-- The square-root change of basis is invertible when its determinant is a
unit, so both new squared rows are still annihilated. -/
theorem annihilates_transformed_square_rows (g a b ap bp : Fin 4 → R) (c d e u : R)
    (ha : ∀ i, a i = c * ap i + e * bp i) (hb : ∀ i, b i = d * ap i + u * bp i)
    (hga : dot g (squareRow a) = 0) (hgb : dot g (squareRow b) = 0)
    (hδ : IsUnit (c * u + d * e)) : dot g (squareRow ap) = 0 ∧ dot g (squareRow bp) = 0 := by
  let x := dot g (squareRow ap)
  let y := dot g (squareRow bp)
  have hx : c ^ 2 * x + e ^ 2 * y = 0 := by
    simp only [dot, squareRow, ha, add_sq_of_charTwo, mul_pow] at hga
    dsimp only [x, y, dot, squareRow]
    linear_combination hga
  have hy : d ^ 2 * x + u ^ 2 * y = 0 := by
    simp only [dot, squareRow, hb, add_sq_of_charTwo, mul_pow] at hgb
    dsimp only [x, y, dot, squareRow]
    linear_combination hgb
  let δ := c * u + d * e
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp (hδ.pow 2)
  have cancel (t : R) (ht : δ ^ 2 * t = 0) : t = 0 := by
    have hinv' : inv * δ ^ 2 = 1 := by rw [mul_comm]; exact hinv
    simpa only [← mul_assoc, hinv', one_mul, mul_zero] using congrArg (fun t => inv * t) ht
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  refine ⟨cancel x ?_, cancel y ?_⟩
  · dsimp only [δ]
    rw [add_sq_of_charTwo]
    linear_combination u ^ 2 * hx + e ^ 2 * hy - (e ^ 2 * u ^ 2 * y) * htwo
  · dsimp only [δ]
    rw [add_sq_of_charTwo]
    linear_combination d ^ 2 * hx + c ^ 2 * hy - (c ^ 2 * d ^ 2 * x) * htwo

omit [CharP R 2] in
/-- Once the two square rows vanish under contraction, only the determinant
term of the square-root basis change remains. -/
theorem rootContraction_change (g a b ap bp : Fin 4 → R) (c d e u : R)
    (ha : ∀ i, a i = c * ap i + e * bp i) (hb : ∀ i, b i = d * ap i + u * bp i)
    (hga : dot g (squareRow ap) = 0) (hgb : dot g (squareRow bp) = 0) :
    rootContraction g a b = (c * u + d * e) * rootContraction g ap bp := by
  simp only [dot, rootContraction, ha, hb]
  simp only [dot, squareRow] at hga hgb
  linear_combination (c * d) * hga + (e * u) * hgb

omit [CharP R 2] in
/-- The determinant of the square-root change is a unit whenever the frame
change and the parameter Jacobian are units. -/
theorem isUnit_square_root_determinant (lam jac δ : R)
    (hlam : IsUnit lam) (hjac : IsUnit jac) (h : lam ^ 2 * jac = δ ^ 2) : IsUnit δ := by
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp ((hlam.pow 2).mul hjac)
  refine isUnit_iff_exists_inv.mpr ⟨δ * inv, ?_⟩
  rw [← mul_assoc, ← pow_two, ← h, hinv]

variable {A : Type*} [CommRing A]

/-- The genuine divided differences, contracted with the local dual section,
are the difference of the two regular local primitives in the first
parameter's frame. All data of the lifted overlap stay in the lifting ring
until the exact reduction-by-two step. -/
theorem divided_overlap_eq_primitive_difference [IsReduced R]
    {red : A →+* R} (hred : ExactReductionByTwo red)
    (lam z Z c d e u : A) (a b ap bp divided : Fin 4 → A) (g : Fin 4 → R)
    (jac Az AZ hZ : R)
    (hLam : red lam = red c ^ 2 + red z * red d ^ 2)
    (hLamZ : red lam * red Z = red e ^ 2 + red z * red u ^ 2)
    (hLamUnit : IsUnit (red lam)) (hJacUnit : IsUnit jac)
    (hJac : red lam ^ 2 * jac = (red c * red u + red d * red e) ^ 2)
    (ha : ∀ i, red (a i) = red c * red (ap i) + red e * red (bp i))
    (hb : ∀ i, red (b i) = red d * red (ap i) + red u * red (bp i))
    (hga : dot g (squareRow (red ∘ a)) = 0) (hgb : dot g (squareRow (red ∘ b)) = 0)
    (hdiv : ∀ i, ((a i) ^ 2 + z * (b i) ^ 2) - lam * ((ap i) ^ 2 + Z * (bp i) ^ 2) =
      2 * divided i)
    (hq : Az ^ 2 + red z * rootContraction g (red ∘ a) (red ∘ b) ^ 2 =
      jac ^ 2 * (AZ ^ 2 + red Z * hZ ^ 2))
    (hH : rootContraction g (red ∘ a) (red ∘ b) ^ 2 = jac ^ 3 * hZ ^ 2) :
    dot g (red ∘ divided) = Az + jac * AZ := by
  let δ := red c * red u + red d * red e
  let α := red c * red e + red d * red u * red z
  have hδ : IsUnit δ := isUnit_square_root_determinant _ _ _ hLamUnit hJacUnit hJac
  obtain ⟨v, w, hv, hw⟩ := hred.exists_transition_errors lam z Z c d e u
    (by simpa only [mul_comm (red z)] using hLam)
    (by simpa only [map_mul, mul_comm (red z)] using hLamZ)
  obtain ⟨hgap, hgbp⟩ := annihilates_transformed_square_rows g
    (red ∘ a) (red ∘ b) (red ∘ ap) (red ∘ bp) (red c) (red d) (red e) (red u)
    ha hb hga hgb hδ
  have hcarry : dot g (red ∘ divided) = α * rootContraction g (red ∘ ap) (red ∘ bp) :=
    contract_actual_carry hred lam z Z c d e u v w a b ap bp divided g hv hw ha hb hdiv hgap hgbp
  have hcontraction : rootContraction g (red ∘ a) (red ∘ b) =
      δ * rootContraction g (red ∘ ap) (red ∘ bp) :=
    rootContraction_change g (red ∘ a) (red ∘ b) (red ∘ ap) (red ∘ bp)
      (red c) (red d) (red e) (red u) ha hb hgap hgbp
  have hprimitives : δ * (Az + jac * AZ) = α * rootContraction g (red ∘ a) (red ∘ b) :=
    quadratic_primitives_change (red z) (red Z) (red lam) (red c) (red d) (red e) (red u)
      jac Az AZ _ hZ hLam hLamZ hJac hq hH
  have hm : δ * dot g (red ∘ divided) = δ * (Az + jac * AZ) := by
    rw [hcarry, hprimitives, hcontraction]
    ring
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp hδ
  have hinv' : inv * δ = 1 := by rw [mul_comm, hinv]
  simpa only [← mul_assoc, hinv', one_mul] using congrArg (fun t => inv * t) hm

#print axioms annihilates_square_rows
#print axioms divided_overlap_eq_primitive_difference

end HartshorneC.WittCurve
