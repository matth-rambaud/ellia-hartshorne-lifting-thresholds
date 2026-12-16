module

public import HartshorneC.RatioStep

/-! Digit-by-digit correction on a single fixed thickening. All cocycles
are read on the original special fibre. -/

@[expose] public section

namespace HartshorneC.Ratios

variable {A S : Type*} [CommRing A] [CommRing S]

/-- The order-m comparison of local equations on an overlap. -/
structure Change (z e v X Y x y a b : A) : Prop where
  unit : IsUnit v
  fst : v*e*X = x+z*a
  snd : v*Y = y+z*b

def error (e v x y a b T U : A) : A := v^2*e*T - U + (a*y - b*x)

def numerator (z X Y T : A) : A := X*Y + z*T

variable {z e v X Y x y a b : A} (h : Change z e v X Y x y a b)

include h in
theorem Change.expansion (T U : A) :
    v^2 * cross e (numerator z X Y T) (Y^2) (numerator z x y U) (y^2) =
    z * (error e v x y a b T U * y^2) +
      z^2 * (y * remainder x y U a b 0 - z*U*b^2) := by
  calc
    _ = ((v*e*X)*(v*Y) + z*(v^2*e*T))*y^2 - (v*Y)^2*(x*y + z*U) := by
      unfold cross numerator
      ring
    _ = _ := by
      rw [h.fst, h.snd]
      unfold error remainder
      ring

include h in
theorem Change.weight (ρ : A →+* S) (hz : ρ z = 0) :
    ρ (x*y) = ρ (v^2*e) * ρ (X*Y) := by
  have hf := congrArg ρ h.fst
  have hg := congrArg ρ h.snd
  simp only [map_mul, map_add, hz, zero_mul, add_zero] at hf hg
  rw [map_mul, ← hf, ← hg, map_mul, map_pow, map_mul]
  ring

include h in
theorem Change.reduced_cross (ρ : A →+* S) (hz : ρ z = 0) (T U : A) :
    ρ e * ρ (numerator z X Y T) * ρ (y^2) = ρ (Y^2) * ρ (numerator z x y U) := by
  have hf := congrArg ρ h.fst
  have hg := congrArg ρ h.snd
  simp only [map_mul, map_add, hz, zero_mul, add_zero] at hf hg
  simp only [numerator, map_add, map_mul, map_pow, hz, zero_mul, add_zero]
  rw [← hf, ← hg]
  ring

include h in
theorem Change.early_digit (ρ : A →+* S) (T U d r : A)
    (hz : ∃ c, z = d*c ∧ ρ c = 0)
    (hd : error e v x y a b T U = d*r) :
    ∃ Q : A, cross e (numerator z X Y T) (Y^2) (numerator z x y U) (y^2) = z*d*Q ∧
      ρ Q * ρ (x*y) = ρ (Y^2) * ρ (x*y) * ρ r := by
  obtain ⟨c, hc, hc'⟩ := hz
  have hz' : ρ z = 0 := by rw [hc, map_mul, hc', mul_zero]
  let P := y * remainder x y U a b 0 - z*U*b^2
  obtain ⟨Q, hQ⟩ : v^2 ∣ r*y^2 + c*P := (h.unit.pow 2).dvd
  refine ⟨Q, ?_, ?_⟩
  · apply (h.unit.pow 2).isRegular.left
    change v^2 * _ = v^2 * _
    rw [h.expansion T U]
    change z * (error _ _ _ _ _ _ _ _ * y^2) + z^2*P = _
    rw [hd]
    linear_combination z*d*hQ + z*P*hc
  · have hq := congrArg ρ hQ
    have hg := congrArg ρ h.snd
    simp only [map_mul, map_pow, map_add, hc', hz', zero_mul, add_zero] at hq hg
    apply ((h.unit.map ρ).pow 2).isRegular.left
    change ρ v^2 * (ρ Q * ρ (x*y)) = ρ v^2 * (ρ (Y^2) * ρ (x*y) * ρ r)
    rw [← mul_assoc, ← hq, ← hg, map_pow]
    ring

include h in
/-- The order-2m discrepancy on a fixed, possibly longer thickening.
The cubic term need only vanish after reduction of its coefficient. -/
theorem Change.last_digit (ρ : A →+* S) (hz : ρ z = 0) (T U r : A)
    (hd : error e v x y a b T U = z*r) :
    ∃ Q : A, ∃ c : S,
      cross e (numerator z X Y T) (Y^2) (numerator z x y U) (y^2) = z^2*Q ∧
      ρ Q * ρ (x*y)^2 = ρ (Y^2) * ρ (x*y) * c ∧
      ρ x ∣ c ∧ ρ y ∣ c - (-(ρ (v^2*e)*ρ T)^2 - (-(ρ U)^2)) := by
  let P := remainder x y U a b r
  obtain ⟨Q,hQ⟩ : v^2 ∣ y*P - z*U*b^2 := (h.unit.pow 2).dvd
  have hv : IsLeftRegular (ρ v) := (h.unit.map ρ).isRegular.left
  have hy : ρ v * ρ Y = ρ y := by simpa [hz] using congrArg ρ h.snd
  have hq : (ρ v)^2 * ρ Q = ρ y * ρ P := by simpa [hz] using congrArg ρ hQ.symm
  have ht : ρ (v^2*e)*ρ T - ρ U + (ρ a * ρ y - ρ b * ρ x) = 0 := by
    simpa [error, hz] using congrArg ρ hd
  refine ⟨Q, ρ x * ρ P, ?_, ?_, ?_⟩
  · apply (h.unit.pow 2).isRegular.left
    change v^2 * _ = v^2 * _
    rw [h.expansion T U, hd]
    unfold P remainder at hQ
    unfold remainder
    linear_combination z^2*hQ
  · simpa only [map_mul, map_pow] using second_frame _ _ _ _ _ _ hv hy hq
  · have hP : ρ P = remainder (ρ x) (ρ y) (ρ U) (ρ a) (ρ b) (ρ r) := by
      simp [P, remainder, map_ofNat]
    rw [hP]
    exact branch_values _ _ _ _ _ _ _ _ ht

theorem add_digit (t e v x y a b T U T' U' d r : A)
    (hd : error e v x y a b T U = d*r)
    (hnext : t ∣ r - (v^2*e*T' - U')) :
    d*t ∣ error e v x y a b (T-d*T') (U-d*U') := by
  obtain ⟨s,hs⟩ := hnext
  refine ⟨s, ?_⟩
  unfold error at *
  linear_combination hd + d * hs

end HartshorneC.Ratios
