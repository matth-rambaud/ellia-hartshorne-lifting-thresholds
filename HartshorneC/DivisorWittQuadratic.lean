module

public import HartshorneC.DivisorWittMinors

@[expose] public section

namespace HartshorneC.WittCurve

variable {R : Type*} [CommRing R]

/-- The row obtained by applying the local derivative entrywise. -/
def dRow (D : R →+ R) (f : Fin 4 → R) : Fin 4 → R := fun i => D (f i)

/-- The row obtained by squaring each coordinate. -/
def squareRow (f : Fin 4 → R) : Fin 4 → R := fun i => f i ^ 2

/-- Sum over the six unordered pairs of distinct indices. -/
def pairSum (f : Fin 4 → R) : R :=
  f 0 * f 1 + f 0 * f 2 + f 0 * f 3 + f 1 * f 2 + f 1 * f 3 + f 2 * f 3

/-- The product of the four coordinate representatives. -/
def rowProduct (f : Fin 4 → R) : R := f 0 * f 1 * f 2 * f 3

/-- The local coefficient of the quadratic differential. -/
def quadratic (f g : Fin 4 → R) (ρ : R) : R :=
  pairSum (fun i => f i * g i) + ρ * rowProduct f

/-- The coefficient obtained by contracting the two square-root rows. -/
def rootContraction (g a b : Fin 4 → R) : R := dot g fun i => a i * b i

theorem dot_comm (f g : Fin 4 → R) : dot f g = dot g f := by
  unfold dot
  ring

section characteristicTwo

variable [CharP R 2]

theorem neg_eq_self_of_charTwo (x : R) : -x = x := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  linear_combination -x * htwo

theorem sub_eq_add_of_charTwo (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_of_charTwo]

theorem add_sq_of_charTwo (x y : R) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  linear_combination (x * y) * htwo

theorem dot_sq_of_charTwo (f g : Fin 4 → R) : dot f g ^ 2 = dot (squareRow f) (squareRow g) := by
  simp only [dot, squareRow, add_sq_of_charTwo, mul_pow]

end characteristicTwo

section derivative

variable (D : R →+ R) (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
include leibniz

theorem map_dot (f g : Fin 4 → R) : D (dot f g) = dot (dRow D f) g + dot f (dRow D g) := by
  simp only [dot, dRow, map_add, leibniz]
  ring

/-- On a chart where the `i`th section is invertible, the derivative of
a coordinate ratio gives the corresponding minor. -/
theorem minor_of_ratio (f : Fin 4 → R) (i j : Fin 4) (r : R) (hr : f j = f i * r) :
    minor f (dRow D f) i j = f i ^ 2 * D r := by
  simp only [minor, dRow, hr, leibniz]
  ring

/-- A unit derivative of a projective coordinate ratio gives a unit pivot. -/
theorem isUnit_minor_of_ratio (f : Fin 4 → R) (i j : Fin 4) (r : R) (hr : f j = f i * r)
    (hi : IsUnit (f i)) (hDr : IsUnit (D r)) : IsUnit (minor f (dRow D f) i j) := by
  rw [minor_of_ratio D leibniz f i j r hr]
  exact (hi.pow 2).mul hDr

theorem dot_derivative_annihilators (squareZero : ∀ r, D (D r) = 0)
    (f g : Fin 4 → R) (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0) :
    dot f (dRow D g) = 0 ∧ dot (dRow D f) (dRow D g) = 0 := by
  constructor
  · have hh := congrArg D hfg
    simpa only [map_dot D leibniz, hdfg, zero_add, map_zero] using hh
  · have hh := congrArg D hdfg
    have hz : dRow D (dRow D f) = fun _ => 0 := funext (fun i => squareZero (f i))
    rw [map_dot D leibniz, hz, map_zero] at hh
    simpa only [dot, zero_mul, zero_add] using hh

theorem map_minor_derivative_zero (squareZero : ∀ r, D (D r) = 0)
    (f : Fin 4 → R) (i j : Fin 4) : D (minor f (dRow D f) i j) = 0 := by
  simp only [minor, dRow, map_sub, leibniz, squareZero, mul_zero, add_zero]
  ring

theorem map_complementaryScalar_zero (squareZero : ∀ r, D (D r) = 0)
    (f g : Fin 4 → R) (ρ : R)
    (hc : ComplementaryMinors f (dRow D f) g (dRow D g) ρ)
    (hu : IsUnit (minor f (dRow D f) 0 1)) : D ρ = 0 := by
  have hd := congrArg D hc.minor23
  rw [map_minor_derivative_zero D leibniz squareZero, leibniz,
    map_minor_derivative_zero D leibniz squareZero, mul_zero, add_zero] at hd
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp hu
  have hm := congrArg (fun x => x * inv) hd.symm
  simpa only [mul_assoc, hinv, mul_one, zero_mul] using hm

variable [CharP R 2]

theorem map_sq_of_charTwo (x : R) : D (x ^ 2) = 0 := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rw [pow_two, leibniz, mul_comm x, ← two_mul, htwo, zero_mul]

private theorem map_pairSum_of_sum_zero (f g : Fin 4 → R) (h : dot f g = 0) :
    D (pairSum (fun i => f i * g i)) =
      dot (squareRow g) (fun i => f i * D (f i)) +
      dot (squareRow f) (fun i => g i * D (g i)) := by
  let u := fun i => f i * g i
  let du := dRow D u
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := h
  have hpair : D (pairSum u) = (u 0 + u 1 + u 2 + u 3) * (du 0 + du 1 + du 2 + du 3) - dot u du := by
    simp only [pairSum, map_add, leibniz, dot, du, dRow]
    ring
  change D (pairSum u) = _
  rw [hpair, hsum, zero_mul, zero_sub, neg_eq_self_of_charTwo]
  simp only [dot, u, du, dRow, squareRow, leibniz]
  ring

private def weightedMinors (f g dg : Fin 4 → R) : R :=
  f 0 * f 1 * minor g dg 0 1 + f 0 * f 2 * minor g dg 0 2 +
  f 0 * f 3 * minor g dg 0 3 + f 1 * f 2 * minor g dg 1 2 +
  f 1 * f 3 * minor g dg 1 3 + f 2 * f 3 * minor g dg 2 3

omit leibniz in
private theorem diagonal_eq_weightedMinors (f g dg : Fin 4 → R) (h : dot f g = 0) :
    dot (squareRow f) (fun i => g i * dg i) = weightedMinors f g dg := by
  have hh : dot (squareRow f) (fun i => g i * dg i) + weightedMinors f g dg =
      dot f g * dot f dg := by
    simp only [dot, squareRow, weightedMinors, minor, sub_eq_add_of_charTwo]
    ring
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rw [h, zero_mul] at hh
  linear_combination hh - weightedMinors f g dg * htwo

private theorem weightedMinors_eq_product_derivative (f g : Fin 4 → R) (ρ : R)
    (hc : ComplementaryMinors f (dRow D f) g (dRow D g) ρ) :
    weightedMinors f g (dRow D g) = ρ * D (rowProduct f) := by
  calc
    _ = (3 : R) * (ρ * D (rowProduct f)) := by
      rw [weightedMinors, hc.minor01, hc.minor02, hc.minor03, hc.minor12, hc.minor13, hc.minor23]
      simp only [minor, neg_eq_self_of_charTwo, sub_eq_add_of_charTwo, dRow, rowProduct, leibniz]
      ring
    _ = _ := by
      have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
      have hthree : (3 : R) = 1 := by linear_combination htwo
      rw [hthree, one_mul]

/-- The derivative of the quadratic coefficient is the square of the root
contraction when the complementary scalar has zero derivative. -/
theorem quadratic_derivative_of_scalar_closed
    (z ρ : R) (f g a b : Fin 4 → R) (hz : D z = 1)
    (hf : ∀ i, f i = a i ^ 2 + z * b i ^ 2)
    (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (hc : ComplementaryMinors f (dRow D f) g (dRow D g) ρ)
    (hρ : D ρ = 0) :
    D (quadratic f g ρ) = rootContraction g a b ^ 2 := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hcanc : ∀ x : R, x + x = 0 := fun x => by rw [← two_mul, htwo, zero_mul]
  have hd : D (quadratic f g ρ) = dot (squareRow g) (fun i => f i * D (f i)) := by
    simp only [quadratic, map_add, map_pairSum_of_sum_zero D leibniz f g hfg, leibniz, hρ, zero_mul, zero_add]
    change (dot (squareRow g) (fun i => f i * D (f i)) +
      dot (squareRow f) (fun i => g i * dRow D g i)) + _ = _
    rw [diagonal_eq_weightedMinors f g (dRow D g) hfg,
      weightedMinors_eq_product_derivative D leibniz f g ρ hc, add_assoc, hcanc, add_zero]
  have hdf : ∀ i, D (f i) = b i ^ 2 := by
    intro i
    rw [hf i, map_add, map_sq_of_charTwo D leibniz, leibniz, hz,
      map_sq_of_charTwo D leibniz, mul_zero, add_zero, one_mul, zero_add]
  have hterm : (fun i => f i * D (f i)) =
      fun i => (a i * b i) ^ 2 + z * (D (f i)) ^ 2 := by
    funext i
    rw [hdf i, hf i]
    ring
  rw [hd, hterm]
  calc
    _ = dot (squareRow g) (squareRow fun i => a i * b i) +
          z * dot (squareRow g) (squareRow (dRow D f)) := by
      simp only [dot, squareRow, dRow]
      ring
    _ = _ := by
      rw [← dot_sq_of_charTwo, ← dot_sq_of_charTwo, dot_comm g (dRow D f), hdfg,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      rfl

/-- The derivative identity on the chart where the first two columns are a
unit pivot. -/
theorem quadratic_derivative (squareZero : ∀ r, D (D r) = 0)
    (z ρ : R) (f g a b : Fin 4 → R) (hz : D z = 1)
    (hf : ∀ i, f i = a i ^ 2 + z * b i ^ 2)
    (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (hc : ComplementaryMinors f (dRow D f) g (dRow D g) ρ)
    (hu : IsUnit (minor f (dRow D f) 0 1)) :
    D (quadratic f g ρ) = rootContraction g a b ^ 2 :=
  quadratic_derivative_of_scalar_closed D leibniz z ρ f g a b hz hf hfg hdfg hc
    (map_complementaryScalar_zero D leibniz squareZero f g ρ hc hu)

/-- The annihilator conditions supply the complementary scalar and the local
quadratic coefficient without any additional compatibility assumption. -/
theorem exists_quadratic_derivative (squareZero : ∀ r, D (D r) = 0)
    (z : R) (f g a b : Fin 4 → R) (hz : D z = 1)
    (hf : ∀ i, f i = a i ^ 2 + z * b i ^ 2)
    (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (hu : IsUnit (minor f (dRow D f) 0 1)) :
    ∃ ρ, ComplementaryMinors f (dRow D f) g (dRow D g) ρ ∧
      D (quadratic f g ρ) = rootContraction g a b ^ 2 := by
  obtain ⟨hdg, hddg⟩ := dot_derivative_annihilators D leibniz squareZero f g hfg hdfg
  obtain ⟨ρ, hc, _⟩ := existsUnique_complementaryMinors f (dRow D f) g (dRow D g)
    hfg hdfg hdg hddg hu
  exact ⟨ρ, hc, quadratic_derivative D leibniz squareZero z ρ f g a b hz hf hfg hdfg hc hu⟩

end derivative

#print axioms quadratic_derivative
#print axioms exists_quadratic_derivative

end HartshorneC.WittCurve
