module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic
public import HartshorneC.DivisorNode

@[expose] public section

namespace HartshorneC

/-- Multiplication by `a` is injective modulo each power of `t` through
degree `n` if it is injective on the degree-zero quotient and the successive
graded pieces have the indicated cancellation property. -/
theorem cancel_mod_powers
    {R : Type*} [CommRing R] (t a r : R) (n : ℕ)
    (graded : ∀ i < n, ∀ x : R,
      t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set R) → t ∣ x)
    (areg : ∀ x : R, t ∣ a * x → t ∣ x) :
    ∀ i ≤ n, t ^ i ∣ a * r → t ^ i ∣ r := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
      intro hi har
      have hpower : t ^ i ∣ t ^ (i + 1) := ⟨t, pow_succ t i⟩
      obtain ⟨s, hs⟩ := ih (by omega) (hpower.trans har)
      have hmem : t ^ i * (a * s) ∈ Ideal.span ({t ^ (i + 1)} : Set R) := by
        apply Ideal.mem_span_singleton.mpr
        have heq : t ^ i * (a * s) = a * r := by rw [hs]; ring
        rwa [heq]
      obtain ⟨u, hu⟩ := areg s (graded i (by omega) (a * s) hmem)
      refine ⟨u, ?_⟩
      rw [hs, hu, pow_succ]
      ring

/-- An element annihilated by `a` is divisible by every power of the
parameter through the nilpotence exponent. -/
theorem annihilator_divisible_by_all_powers
    {R : Type*} [CommRing R] (t a r : R) (n : ℕ)
    (_hn : t ^ n = 0)
    (graded : ∀ i < n, ∀ x : R,
      t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set R) → t ∣ x)
    (areg : ∀ x : R, t ∣ a * x → t ∣ x)
    (har : a * r = 0) : ∀ i ≤ n, t ^ i ∣ r := by
  intro i hi
  exact cancel_mod_powers t a r n graded areg i hi (har.symm ▸ dvd_zero _)

/-- A nilpotent parameter cannot hide a zero divisor whose reduction is
regular: the preceding divisibility conclusion reaches `t^n=0`. -/
theorem regularity_lifts_across_nilpotent
    {R : Type*} [CommRing R] (t a r : R) (n : ℕ)
    (hn : t ^ n = 0)
    (graded : ∀ i < n, ∀ x : R,
      t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set R) → t ∣ x)
    (areg : ∀ x : R, t ∣ a * x → t ∣ x)
    (har : a * r = 0) : r = 0 := by
  have hdiv := annihilator_divisible_by_all_powers t a r n hn graded areg har n le_rfl
  rcases hdiv with ⟨s, hs⟩
  rw [hn] at hs
  simpa using hs

/-- Divisibility in the quotient by `(a)` corresponds to membership in a
two-generator ideal upstairs. -/
theorem quotient_dvd_iff_mem_span_pair
    {R : Type*} [CommRing R] (a b x : R) :
    let q := Ideal.Quotient.mk (Ideal.span ({a} : Set R))
    q b ∣ q x ↔ x ∈ Ideal.span ({a, b} : Set R) := by
  let q := Ideal.Quotient.mk (Ideal.span ({a} : Set R))
  change q b ∣ q x ↔ x ∈ Ideal.span ({a, b} : Set R)
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul q] at hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)
    exact ⟨z, w, by linear_combination -hz⟩
  · rintro ⟨z, w, hzw⟩
    refine ⟨q w, ?_⟩
    rw [← map_mul q]
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr ⟨z, by linear_combination -hzw⟩

/-- Quotienting by an element regular modulo `(t)` preserves the
cancellation property of the successive graded pieces. -/
theorem graded_cancellation_mod_principal
    {R : Type*} [CommRing R] (t a : R) (n : ℕ)
    (graded : ∀ i < n, ∀ x : R,
      t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set R) → t ∣ x)
    (areg : ∀ x : R, t ∣ a * x → t ∣ x) :
    let q := Ideal.Quotient.mk (Ideal.span ({a} : Set R))
    ∀ i < n, ∀ x : R ⧸ Ideal.span ({a} : Set R),
      q t ^ i * x ∈ Ideal.span ({q t ^ (i + 1)} : Set _) → q t ∣ x := by
  let q := Ideal.Quotient.mk (Ideal.span ({a} : Set R))
  change ∀ i < n, ∀ x : R ⧸ Ideal.span ({a} : Set R),
    q t ^ i * x ∈ Ideal.span ({q t ^ (i + 1)} : Set _) → q t ∣ x
  intro i hi x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hdiv : q (t ^ (i + 1)) ∣ q (t ^ i * r) := by
    simp only [map_pow, map_mul]
    exact Ideal.mem_span_singleton.mp hx
  obtain ⟨z, w, hzw⟩ := Ideal.mem_span_pair.mp
    ((quotient_dvd_iff_mem_span_pair a (t ^ (i + 1)) (t ^ i * r)).mp hdiv)
  have htz : t ^ i ∣ a * z := ⟨r - t * w, by
    rw [pow_succ] at hzw
    linear_combination hzw⟩
  obtain ⟨z', hz'⟩ := cancel_mod_powers t a z n graded areg i hi.le htz
  have hmem : t ^ i * (r - a * z') ∈ Ideal.span ({t ^ (i + 1)} : Set R) := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨w, ?_⟩
    rw [hz'] at hzw
    linear_combination -hzw
  obtain ⟨w', hw'⟩ := graded i hi (r - a * z') hmem
  apply (quotient_dvd_iff_mem_span_pair a t r).mpr
  exact Ideal.mem_span_pair.mpr ⟨z', w', by linear_combination -hw'⟩

/-- If the reductions of `a, b` satisfy the nonzerodivisor conditions for a
regular sequence, then `b` remains a nonzerodivisor modulo `(a)`. -/
theorem regularity_mod_principal_lifts_across_nilpotent
    {R : Type*} [CommRing R] (t a b : R) (n : ℕ)
    (hn : t ^ n = 0)
    (graded : ∀ i < n, ∀ x : R,
      t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set R) → t ∣ x)
    (areg : ∀ x : R, t ∣ a * x → t ∣ x)
    (breg : ∀ x : R, b * x ∈ Ideal.span ({a, t} : Set R) →
      x ∈ Ideal.span ({a, t} : Set R)) :
    let q := Ideal.Quotient.mk (Ideal.span ({a} : Set R))
    ∀ x : R, q (b * x) = 0 → q x = 0 := by
  let q := Ideal.Quotient.mk (Ideal.span ({a} : Set R))
  change ∀ x : R, q (b * x) = 0 → q x = 0
  have hnil : q t ^ n = 0 := by rw [← map_pow, hn, map_zero]
  have hb : ∀ y, q t ∣ q b * y → q t ∣ y := by
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul q] at hy
    exact (quotient_dvd_iff_mem_span_pair a t x).mpr
      (breg x ((quotient_dvd_iff_mem_span_pair a t (b * x)).mp hy))
  intro x hx
  exact regularity_lifts_across_nilpotent (q t) (q b) (q x) n hnil
    (graded_cancellation_mod_principal t a n graded areg) hb
    (by simpa only [map_mul] using hx)

/-- Cross multiplication identifies the two numerators and the two
denominators up to units. Both pairs need only satisfy the nonzerodivisor
conditions for a regular sequence on the reduction modulo `(t)`. -/
theorem associated_divisors_of_cross_mul
    {R : Type*} [CommRing R] (t fᵢ gᵢ fⱼ gⱼ : R) (n : ℕ) (u : Rˣ)
    (hn : t ^ n = 0)
    (graded : ∀ i < n, ∀ x : R,
      t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set R) → t ∣ x)
    (hfi : ∀ x : R, t ∣ fᵢ * x → t ∣ x)
    (hfj : ∀ x : R, t ∣ fⱼ * x → t ∣ x)
    (hgi : ∀ x : R, gᵢ * x ∈ Ideal.span ({fᵢ, t} : Set R) →
      x ∈ Ideal.span ({fᵢ, t} : Set R))
    (hgj : ∀ x : R, gⱼ * x ∈ Ideal.span ({fⱼ, t} : Set R) →
      x ∈ Ideal.span ({fⱼ, t} : Set R))
    (hcross : fᵢ * gⱼ = ↑u * (fⱼ * gᵢ)) :
    Associated fᵢ fⱼ ∧ Associated gᵢ gⱼ := by
  have hfi_cancel : IsLeftRegular fᵢ :=
    isLeftRegular_iff_right_eq_zero_of_mul.mpr
      (fun x => regularity_lifts_across_nilpotent t fᵢ x n hn graded hfi)
  have hij : fᵢ ∣ fⱼ := by
    apply divisor_cancellation_mod_principal fᵢ gᵢ fⱼ
      (regularity_mod_principal_lifts_across_nilpotent t fᵢ gᵢ n hn graded hfi hgi)
    rw [mul_comm gᵢ fⱼ, ← Units.dvd_mul_left (u := u), ← hcross]
    exact dvd_mul_right _ _
  have hji : fⱼ ∣ fᵢ := by
    apply divisor_cancellation_mod_principal fⱼ gⱼ fᵢ
      (regularity_mod_principal_lifts_across_nilpotent t fⱼ gⱼ n hn graded hfj hgj)
    rw [mul_comm gⱼ fᵢ, hcross, Units.dvd_mul_left]
    exact dvd_mul_right _ _
  obtain ⟨v, hv⟩ := hij
  obtain ⟨w, hw⟩ := hji
  have hunit : v * w = 1 := hfi_cancel (by
    change fᵢ * (v * w) = fᵢ * 1
    rw [← mul_assoc, ← hv, ← hw, mul_one])
  let vUnit : Rˣ := ⟨v, w, hunit, by rw [mul_comm]; exact hunit⟩
  refine ⟨⟨vUnit, hv.symm⟩, ⟨u * vUnit, ?_⟩⟩
  apply hfi_cancel
  calc
    fᵢ * (gᵢ * ↑(u * vUnit)) = ↑u * ((fᵢ * v) * gᵢ) := by
      change fᵢ * (gᵢ * (↑u * v)) = _
      ring
    _ = ↑u * (fⱼ * gᵢ) := by rw [← hv]
    _ = fᵢ * gⱼ := hcross.symm

end HartshorneC
