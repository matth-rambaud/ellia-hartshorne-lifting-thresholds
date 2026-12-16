module

public import HartshorneC.DivisorWittFirstOrderMaps
public import Mathlib.RingTheory.Nilpotent.Basic

/-! Elementary operations on corrections of homogeneous rows and the
resulting affine ratio differences. -/

@[expose] public noncomputable section

namespace HartshorneC.WittCurve

universe u

variable {A R : Type u} [CommRing A] [CommRing R] {red : A →+* R}
  (he : ExactReductionByTwo red) (hs : Function.Surjective red)

include he hs in
/-- A unit on the special fibre lifts to a unit in the first-order ring. -/
theorem isUnit_of_exact_reduction_by_two (h₂ : (2 : A) * 2 = 0)
    {a : A} (ha : IsUnit (red a)) : IsUnit a := by
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp ha
  obtain ⟨b, hb⟩ := hs inv
  have hzero : red (a * b - 1) = 0 := by rw [map_sub, map_mul, hb, hinv, map_one, sub_self]
  obtain ⟨c, hc⟩ := (he.kernel_eq_doubles _).mp hzero
  have hn : IsNilpotent (a * b - 1) := ⟨2, by rw [hc, mul_pow, pow_two (2 : A), h₂, zero_mul]⟩
  exact isUnit_of_mul_isUnit_left (sub_add_cancel (a * b) 1 ▸ hn.isUnit_add_one)

/-- Twice a lift commutes with restriction or any compatible square of
coefficient homomorphisms. -/
theorem twiceLift_natural {B S : Type u} [CommRing B] [CommRing S] {red' : B →+* S}
    (he' : ExactReductionByTwo red') (hs' : Function.Surjective red')
    (f : A →+* B) (f₀ : R →+* S) (hcomp : ∀ a, red' (f a) = f₀ (red a)) (r : R) :
    f (twiceLift he hs r) = twiceLift he' hs' (f₀ r) := by
  obtain ⟨a, rfl⟩ := hs r
  rw [← hcomp, twiceLift_apply_reduce, twiceLift_apply_reduce, map_mul, map_ofNat]

/-- After multiplying the second row by its frame transition, the
difference of the normalized ratios is the Euler formula in the first
frame. The multiplicative ratio identities avoid choosing units for
both denominators. -/
theorem normalized_ratio_difference (x y u v r s : A) (a δx δu : R)
    (hu : IsUnit u) (ha : red u * a = 1) (hr : r * u = x) (ht : s * v = y)
    (hx : x - y = twiceLift he hs δx) (hd : u - v = twiceLift he hs δu) :
    r - s = twiceLift he hs ((δx - red s * δu) * a) := by
  apply hu.mul_left_inj.mp
  rw [mul_comm (twiceLift he hs _) u, ← twiceLift_mul, mul_left_comm (red u), ha,
    mul_one, map_sub, twiceLift_mul, ← hx, ← hd]
  linear_combination hr - ht

#print axioms normalized_ratio_difference

end HartshorneC.WittCurve
