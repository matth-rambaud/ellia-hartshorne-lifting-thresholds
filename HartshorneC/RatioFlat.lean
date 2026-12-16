module

public import HartshorneC.RatioCocycle
public import HartshorneC.DivisorFlat

/-! The two cancellation inputs for the discrepancy calculation over
an affine open in a flat lift of length 2m+1. -/

@[expose] public noncomputable section

namespace HartshorneC.Ratios

variable {R A S : Type} [CommRing R] [IsDomain R] [CommRing A] [CommRing S]

theorem cancel_over_flat_trunc {π : R} (hπ : π ≠ 0) {n : ℕ}
    [Algebra (Trunc π n) A] [Module.Flat (Trunc π n) A]
    (ρ : A →+* S) (i : ℕ) (hi : i ≤ n)
    (hρ : ρ (algebraMap (Trunc π n) A (truncMap π n π)) ^ (n-i) = 0)
    (r : A) (hr : algebraMap (Trunc π n) A (truncMap π n π) ^ i * r = 0) :
    ρ r = 0 := by
  let t := truncMap π n π
  have he := flat_mul_exact (B := A) (t^(n-i)) (t^i) (trunc_parameter_mul_exact π hπ hi)
  obtain ⟨s, hs⟩ := (he r).mp (by simpa only [map_pow] using hr)
  change algebraMap (Trunc π n) A (t^(n-i)) * s = r at hs
  rw [← hs, map_mul, map_pow, map_pow, hρ, zero_mul]

theorem two_orders {π : R} (hπ : π ≠ 0) {m : ℕ} (hm : 0 < m)
    [Algebra (Trunc π (2*m+1)) A] [Module.Flat (Trunc π (2*m+1)) A]
    {T : Type} [CommRing T] (ρ : A →+* S) (σ : A →+* T) :
    let t := algebraMap (Trunc π (2*m+1)) A (truncMap π (2*m+1) π)
    ρ t ^ m = 0 → σ t = 0 →
    (t^m)^3 = 0 ∧
    (∀ x : A, t^m*x = 0 → ρ x = 0) ∧
    (∀ x : A, (t^m)^2*x = 0 → σ x = 0) := by
  intro t hρ hσ
  refine ⟨?_, cancel_over_flat_trunc hπ ρ m (by omega) ?_, ?_⟩
  · rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega : 2*m+1 ≤ m*3) (trunc_parameter_pow_eq_zero π _)
  · change ρ t ^ (2*m+1-m) = 0
    exact pow_eq_zero_of_le (by omega) hρ
  · intro x hx
    rw [← pow_mul] at hx
    apply cancel_over_flat_trunc hπ σ (m*2) (by omega) _ x hx
    change σ t ^ (2*m+1-m*2) = 0
    rw [hσ, zero_pow (by omega)]

/-- Membership of the residue correction in (x,y) suffices for an
honest pair at order m+1. -/
theorem split_at_next_order {B : Type*} [CommRing B] (t x y T : B)
    {m : ℕ} (hm : 0 < m) (hn : t^(m+1) = 0)
    (h : ∃ a b, t ∣ T - (a*y + b*x)) :
    ∃ a b, (x*y + t^m*T)*(y - t^m*b) = (x + t^m*a)*y^2 := by
  obtain ⟨a, b, s, hs⟩ := h
  refine ⟨a, b, split_correction x y T a b (t^m) ?_ ?_⟩
  · rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega : m+1 ≤ m*2) hn
  · rw [hs, ← mul_assoc, ← pow_succ, hn, zero_mul]

theorem correction_in_span {B C : Type*} [CommRing B] [CommRing C] (ρ : B →+* C)
    (hρ : Function.Surjective ρ) (t x y T : B)
    (hk : RingHom.ker ρ = Ideal.span {t})
    (ht : ρ T ∈ Ideal.span ({ρ x, ρ y} : Set C)) :
    ∃ a b, t ∣ T - (a*y + b*x) := by
  obtain ⟨b, a, h⟩ := Ideal.mem_span_pair.mp ht
  obtain ⟨a, rfl⟩ := hρ a
  obtain ⟨b, rfl⟩ := hρ b
  refine ⟨a, b, Ideal.mem_span_singleton.mp ?_⟩
  rw [← hk, RingHom.mem_ker, map_sub, map_add, map_mul, map_mul]
  linear_combination -h

end HartshorneC.Ratios
