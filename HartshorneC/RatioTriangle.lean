module

public import HartshorneC.RatioDigits

/-! A single cocycle calculation for all coefficients of the
discrepancy on a fixed nilpotent thickening. -/

@[expose] public section

namespace HartshorneC.Ratios

variable {A S : Type*} [CommRing A] [CommRing S]

/-- A cleared quotient on one overlap, expressed in the second frame. -/
def Digit (ρ : A →+* S) (z d e X Y T x y U : A) (n : ℕ) (u : S) : Prop :=
  ∃ q, cross e (numerator z X Y T) (Y^2) (numerator z x y U) (y^2) = z*d*q ∧
    ρ q * ρ (x*y)^n = ρ (Y^2) * ρ (x*y) * u

variable {ρ : A →+* S} {z d e h X Y T x y U l m V v a b : A} {n : ℕ}
    {u r s : S}

theorem Digit.triangle
    (h₁ : Digit ρ z d e X Y T x y U n u)
    (h₂ : Digit ρ z d h x y U l m V n r)
    (h₃ : Digit ρ z d (e*h) X Y T l m V n s)
    (hc : Change z h v x y l m a b) (hz : ρ z = 0)
    (cancel : ∀ t, z*d*t = 0 → ρ t = 0)
    (hB : IsLeftRegular (ρ (Y^2))) (hD : IsLeftRegular (ρ (y^2)))
    (hF : IsLeftRegular (ρ (l*m))) :
    ρ (v^2*h)^n * u + r = s := by
  obtain ⟨q, hq, hu⟩ := h₁
  obtain ⟨p, hp, hr⟩ := h₂
  obtain ⟨j, hj, hs⟩ := h₃
  have ht := reduced_triangle ρ (z*d) cancel _ _ _ _ _ _ _ _ q p j hq hp hj
  have hf : ρ h * ρ (x*y) * ρ (m^2) = ρ (y^2) * ρ (l*m) := by
    simpa only [numerator, map_add, map_mul, hz, zero_mul, add_zero]
      using hc.reduced_cross ρ hz U V
  have hw : ρ (l*m)^n = ρ (v^2*h)^n * ρ (x*y)^n := by
    rw [hc.weight ρ hz, mul_pow]
  exact coefficient_triangle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hB hD hF hf hw hu hr hs ht

theorem Digit.map {B P : Type*} [CommRing B] [CommRing P]
    (hd : Digit ρ z d e X Y T x y U n u)
    (f : A →+* B) (g : S →+* P) (σ : B →+* P) (he : ∀ r, g (ρ r) = σ (f r)) :
    Digit σ (f z) (f d) (f e) (f X) (f Y) (f T) (f x) (f y) (f U) n (g u) := by
  obtain ⟨q, hq, hu⟩ := hd
  refine ⟨f q, ?_, ?_⟩
  · simpa only [cross, numerator, map_sub, map_add, map_mul, map_pow] using congrArg f hq
  · simp only [map_mul, map_pow] at hu ⊢
    simpa only [map_mul, map_pow, he] using congrArg g hu

theorem Change.map {B : Type*} [CommRing B] (hc : Change z e v X Y x y a b)
    (f : A →+* B) :
    Change (f z) (f e) (f v) (f X) (f Y) (f x) (f y) (f a) (f b) := by
  exact ⟨hc.unit.map f, by simpa only [map_add, map_mul] using congrArg f hc.fst,
    by simpa only [map_add, map_mul] using congrArg f hc.snd⟩

end HartshorneC.Ratios
