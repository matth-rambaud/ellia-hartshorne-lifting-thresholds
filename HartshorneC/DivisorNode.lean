module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic

@[expose] public section

namespace HartshorneC

/-- The numerator factorization behind the node identity. This ring identity
is valid in every characteristic, including characteristic two. -/
theorem node_square_factorization {R : Type*} [CommRing R] (x y t : R) :
    (x * y + t) * (x * y - t) = x ^ 2 * y ^ 2 - t ^ 2 := by
  ring

/-- The local node calculation behind recovery of the two branches.  It is
stated in the fraction field, where the two equations `x` and `y` are
invertible. -/
theorem node_square_identity {K : Type*} [Field K] (x y t : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hden : y - t / x ≠ 0) :
    (x / y) * (1 + t / (x * y)) =
      (x / (y - t / x)) * (1 - t ^ 2 / (x ^ 2 * y ^ 2)) := by
  have hxy : x * y - t ≠ 0 := by
    intro h
    apply hden
    apply (sub_eq_zero).mpr
    have ht : t = x * y := (sub_eq_zero.mp h).symm
    rw [ht]
    field_simp [hx]
  field_simp [hx, hy, hden, hxy]
  <;> ring

/-- Over a field, the node obstruction being a square forces the first
order correction itself to vanish. -/
theorem square_zero_iff_zero {K : Type*} [Field K] (t : K) :
    t ^ 2 = 0 ↔ t = 0 := by
  constructor
  · intro h
    have hm : t * t = 0 := by simpa [pow_two] using h
    rcases mul_eq_zero.mp hm with hzero | hzero
    · exact hzero
    · exact hzero
  · rintro rfl
    simp

/-- Multiplication by a nonzero local equation is injective on the
polynomial coordinate ring of the affine plane. This is the basic
nonzerodivisor step in the regular-sequence argument at a node. -/
theorem local_equation_is_nonzerodivisor (f : Polynomial (Polynomial ℤ))
    (hf : f ≠ 0) (g : Polynomial (Polynomial ℤ)) : f * g = 0 → g = 0 := by
  intro h
  exact (mul_eq_zero.mp h).resolve_left hf

/-- Cancellation needed when gluing local equations: if `b` is a
nonzerodivisor modulo the principal ideal `(a)`, then divisibility of `b*c`
by `a` forces divisibility of `c` by `a`. This formulation uses only ring
quotients, so it applies to nonreduced Artinian thickenings too. -/
theorem divisor_cancellation_mod_principal
    {R : Type*} [CommRing R] (a b c : R)
    (hb : ∀ z : R,
      Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (b * z) = 0 →
        Ideal.Quotient.mk (Ideal.span ({a} : Set R)) z = 0)
    (hdiv : a ∣ b * c) : a ∣ c := by
  apply Ideal.mem_span_singleton.mp
  have hbc : b * c ∈ Ideal.span ({a} : Set R) :=
    Ideal.mem_span_singleton.mpr hdiv
  have hzero : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (b * c) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 hbc
  have hc := hb c hzero
  exact (Ideal.Quotient.eq_zero_iff_mem).1 hc

end HartshorneC
