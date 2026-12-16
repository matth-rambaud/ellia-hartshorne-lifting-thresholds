module

public import HartshorneC.RatioFlat

/-! Raise the order of the two equations on a fixed ambient thickening.
The two changes of frame are adjusted by the same unit, so that their
quotient continues to equal the transition of the given invertible sheaf.
-/

@[expose] public section

namespace HartshorneC.Ratios

variable {A : Type*} [CommRing A]

/-- The two familiar regular-sequence tests on the special fibre. -/
structure Transverse (t x y : A) : Prop where
  regular : ∀ r, t ∣ x*r → t ∣ r
  regularMod : ∀ r, y*r ∈ Ideal.span ({x,t} : Set A) → r ∈ Ideal.span ({x,t} : Set A)

theorem Transverse.proportional {t x y : A} (h : Transverse t x y) (a b : A)
    (hab : t ∣ a*y - b*x) : ∃ c, t ∣ a-x*c ∧ t ∣ b-y*c := by
  obtain ⟨r, hr⟩ := hab
  have ha : a ∈ Ideal.span ({x,t} : Set A) := h.regularMod a
    (Ideal.mem_span_pair.mpr ⟨b,r, by linear_combination -hr⟩)
  obtain ⟨c, d, he⟩ := Ideal.mem_span_pair.mp ha
  refine ⟨c, ⟨d, ?_⟩, h.regular _ ⟨d*y-r, ?_⟩⟩
  · linear_combination -he
  · linear_combination -hr - y * he

/-- Two local splittings of the correction are compatible to one
further order. All equalities are in the original ring. -/
theorem split_overlap (t z e v x y X Y a b T U A₁ B₁ A₂ B₂ : A)
    (hx : v*e*X = x+z*a) (hy : v*Y = y+z*b)
    (hz : t ∣ z) (ht : z ∣ v^2*e*T - U + (a*y - b*x))
    (hT : t ∣ T - (A₁*Y + B₁*X)) (hU : t ∣ U - (A₂*y + B₂*x)) :
    t ∣ (a + v*e*A₁ - A₂)*y - (b - v*B₁ + B₂)*x := by
  obtain ⟨q,hq⟩ := hz
  obtain ⟨u,hu⟩ := ht
  obtain ⟨r,hr⟩ := hT
  obtain ⟨s,hs⟩ := hU
  refine ⟨q*u - v^2*e*r + s - q*(v*e*A₁*b + v*B₁*a), ?_⟩
  linear_combination hu - v^2*e*hr + hs - v*e*A₁*hy - v*B₁*hx +
    (u - v*e*A₁*b - v*B₁*a)*hq

theorem normalized_step (t z w x X a c A₁ A₂ : A)
    (hx : w*X = x + z*a) (hz : t ∣ z) (ha : t ∣ (a + w*A₁ - A₂) - x*c) :
    t*z ∣ w*(1-z*c)*(X + z*A₁) - (x + z*A₂) := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨q,hq⟩ := hz
  refine ⟨r - q*c*(a+w*A₁), ?_⟩
  linear_combination (1-z*c)*hx + z*hr - z*c*(a+w*A₁)*hq

/-- Once the two node values vanish, the local data lift together.
No cancellation at order m+1, sheaf quotient or meromorphic
localization is needed in this step. -/
theorem raise_order (t e v x y X Y a b T U A₁ B₁ A₂ B₂ : A)
    {m : ℕ} (hm : 0 < m) (hnil : IsNilpotent t) (hv : IsUnit v)
    (hreg : Transverse t x y)
    (hx : v*e*X = x+t^m*a) (hy : v*Y = y+t^m*b)
    (ht : t^m ∣ v^2*e*T - U + (a*y - b*x))
    (hT : t ∣ T - (A₁*Y + B₁*X)) (hU : t ∣ U - (A₂*y + B₂*x)) :
    ∃ w, IsUnit w ∧ t^m ∣ w - v ∧
      t^(m+1) ∣ w*e*(X+t^m*A₁)-(x+t^m*A₂) ∧
      t^(m+1) ∣ w*(Y-t^m*B₁)-(y-t^m*B₂) := by
  have hz : t ∣ t^m := dvd_pow_self t hm.ne'
  obtain ⟨c, hc, hc'⟩ := hreg.proportional _ _
    (split_overlap t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy hz ht hT hU)
  have hn : IsNilpotent (t^m*c) := by
    obtain ⟨n, hn⟩ := hnil.pow_of_pos hm.ne'
    exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩
  refine ⟨v*(1-t^m*c), hv.mul hn.isUnit_one_sub, ⟨-v*c, by ring⟩, ?_, ?_⟩
  · rw [pow_succ', mul_right_comm v _ e]
    exact normalized_step t _ (v*e) x X a c A₁ A₂ hx hz hc
  · rw [pow_succ']
    have hh := normalized_step t _ v y Y b c (-B₁) (-B₂) hy hz
      (by simpa only [mul_neg, sub_eq_add_neg, neg_neg] using hc')
    simpa only [mul_neg, sub_eq_add_neg] using hh

end HartshorneC.Ratios
