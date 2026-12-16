module

public import HartshorneC.DivisorRegular
public import HartshorneC.Ramification
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

open scoped TensorProduct

namespace HartshorneC

/-- Exactness of two successive multiplication maps is preserved by a flat
algebra extension. -/
theorem flat_mul_exact
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (s r : A) (h : Function.Exact (fun x => s * x) (fun x => r * x)) :
    Function.Exact (fun x => algebraMap A B s * x) (fun x => algebraMap A B r * x) := by
  have hrs : r * s = 0 := (h s).mpr ⟨1, mul_one s⟩
  let f := LinearMap.lsmul A A s
  let g := LinearMap.lsmul A A r
  change Function.Exact f g at h
  have ht := Module.Flat.lTensor_exact B h
  let e := TensorProduct.rid A B
  intro b
  constructor
  · intro hb
    have hz : g.lTensor B (b ⊗ₜ[A] 1) = 0 := by
      apply e.injective
      simpa [e, g, Algebra.smul_def] using hb
    obtain ⟨y, hy⟩ := (ht _).mp hz
    refine ⟨e y, ?_⟩
    have hrepr : y = e y ⊗ₜ[A] (1 : A) := (e.symm_apply_apply y).symm
    rw [hrepr] at hy
    simpa [e, f, Algebra.smul_def] using congrArg e hy
  · rintro ⟨b, rfl⟩
    change algebraMap A B r * (algebraMap A B s * b) = 0
    rw [← mul_assoc, ← map_mul, hrs, map_zero, zero_mul]

/-- Multiplication by the parameter to the order of the thickening vanishes
on the truncation and on every algebra over it. -/
theorem trunc_parameter_pow_eq_zero
    {R B : Type} [CommRing R] [CommRing B] (π : R) (n : ℕ)
    [Algebra (Trunc π n) B] :
    algebraMap (Trunc π n) B (truncMap π n π) ^ n = 0 := by
  rw [← map_pow, ← map_pow]
  have h : truncMap π n (π ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [h, map_zero]

/-- On a quotient of a domain by `(π^n)`, the kernel of multiplication by
`π^i` is the image of multiplication by `π^(n-i)`. -/
theorem trunc_parameter_mul_exact
    {R : Type} [CommRing R] [IsDomain R] (π : R) (hπ : π ≠ 0)
    {n i : ℕ} (hi : i ≤ n) :
    let p := truncMap π n π
    Function.Exact (fun x => p ^ (n - i) * x) (fun x => p ^ i * x) := by
  let q := truncMap π n
  change Function.Exact (fun x => q π ^ (n - i) * x) (fun x => q π ^ i * x)
  have hn : q π ^ n = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  intro x
  constructor
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change q π ^ i * q r = 0 → ∃ y, q π ^ (n - i) * y = q r
    intro hr
    rw [← map_pow, ← map_mul] at hr
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)
    have h : r = π ^ (n - i) * w := mul_left_cancel₀ (pow_ne_zero i hπ) (by
      rw [hw, ← mul_assoc, pow_mul_pow_sub π hi])
    refine ⟨q w, ?_⟩
    rw [← map_pow, ← map_mul, ← h]
  · rintro ⟨y, rfl⟩
    change q π ^ i * (q π ^ (n - i) * y) = 0
    rw [← mul_assoc, pow_mul_pow_sub _ hi, hn, zero_mul]

/-- The parameter filtration in a flat algebra over a principal truncation
of a domain has the graded cancellation used for divisor recovery. -/
theorem flat_trunc_graded_cancellation
    {R B : Type} [CommRing R] [IsDomain R] [CommRing B]
    (π : R) (hπ : π ≠ 0) (n : ℕ)
    [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B] :
    let t := algebraMap (Trunc π n) B (truncMap π n π)
    ∀ i < n, ∀ x : B,
      t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set B) → t ∣ x := by
  let p := truncMap π n π
  let t := algebraMap (Trunc π n) B p
  change ∀ i < n, ∀ x : B,
    t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set B) → t ∣ x
  intro i hi x hx
  have h := flat_mul_exact (B := B) (p ^ (n - i)) (p ^ i)
    (trunc_parameter_mul_exact π hπ hi.le)
  rw [map_pow, map_pow] at h
  change Function.Exact (fun x => t ^ (n - i) * x) (fun x => t ^ i * x) at h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  have hz : t ^ i * (x - t * y) = 0 := by
    rw [pow_succ] at hy
    linear_combination hy
  obtain ⟨z, hz⟩ := (h _).mp hz
  change t ^ (n - i) * z = x - t * y at hz
  have hi' : n - i = (n - i - 1) + 1 := by omega
  rw [hi', pow_succ] at hz
  exact ⟨y + t ^ (n - i - 1) * z, by linear_combination -hz⟩

/-- On a flat algebra over a truncation of a DVR, matching fractions give
associated numerators and associated denominators when the two pairs are
regular sequences on the special fibre. The argument needs only that the
parameter be nonzero in the domain before truncation. -/
theorem associated_divisors_of_cross_mul_flat_trunc
    {R B : Type} [CommRing R] [IsDomain R] [CommRing B]
    (π : R) (hπ : π ≠ 0) (n : ℕ)
    [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B]
    (fᵢ gᵢ fⱼ gⱼ : B) (u : Bˣ) :
    let t := algebraMap (Trunc π n) B (truncMap π n π)
    (∀ x : B, t ∣ fᵢ * x → t ∣ x) →
    (∀ x : B, t ∣ fⱼ * x → t ∣ x) →
    (∀ x : B, gᵢ * x ∈ Ideal.span ({fᵢ, t} : Set B) →
      x ∈ Ideal.span ({fᵢ, t} : Set B)) →
    (∀ x : B, gⱼ * x ∈ Ideal.span ({fⱼ, t} : Set B) →
      x ∈ Ideal.span ({fⱼ, t} : Set B)) →
    fᵢ * gⱼ = ↑u * (fⱼ * gᵢ) → Associated fᵢ fⱼ ∧ Associated gᵢ gⱼ :=
  associated_divisors_of_cross_mul _ fᵢ gᵢ fⱼ gⱼ n u
    (trunc_parameter_pow_eq_zero π n) (flat_trunc_graded_cancellation π hπ n)

end HartshorneC
