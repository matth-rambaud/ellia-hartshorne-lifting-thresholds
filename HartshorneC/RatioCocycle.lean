module

public import HartshorneC.OverlapAlgebra
public import Mathlib.Algebra.GroupWithZero.Regular
public import Mathlib.Algebra.Ring.Hom.Defs

/-! Triple overlaps for cleared fractions. The first and the second
discrepancies use the same calculation with different pole frames. -/

@[expose] public section

namespace HartshorneC.Ratios

variable {R S : Type*} [CommRing R] [CommRing S]

theorem cross_triangle (e h A B C D F G : R) :
    D * cross (e*h) A B F G =
      h * G * cross e A B C D + B * cross h C D F G := by
  unfold cross
  ring

/-- Cancel the parameter on a triple overlap. The essential flatness input
is that its annihilator vanishes on the selected lower-order scheme. -/
theorem reduced_triangle (ρ : R →+* S) (z : R) (cancel : ∀ r, z*r = 0 → ρ r = 0)
    (e h A B C D F G q r s : R) (h₁ : cross e A B C D = z*q)
    (h₂ : cross h C D F G = z*r) (h₃ : cross (e*h) A B F G = z*s) :
    ρ D * ρ s = ρ h * ρ G * ρ q + ρ B * ρ r := by
  have ht := cross_triangle e h A B C D F G
  rw [h₁, h₂, h₃] at ht
  have hz : z*(D*s - (h*G*q + B*r)) = 0 := by linear_combination ht
  simpa only [map_sub, map_mul, map_add, sub_eq_zero] using cancel _ hz

/-- In the frame of the third open, the first coefficient is multiplied
by w, the ratio between the second and third pole frames. -/
theorem coefficient_triangle (h B C D F G q r s d l w u v t : S)
    (hB : IsLeftRegular B) (hD : IsLeftRegular D) (hF : IsLeftRegular F)
    (hf : h*C*G = D*F) (hw : l = w*d)
    (h₁ : q*d = B*C*u) (h₂ : r*l = D*F*v) (h₃ : s*l = B*F*t)
    (ht : D*s = h*G*q + B*r) :
    w*u + v = t := by
  apply hF
  apply hB
  apply hD
  change D*(B*(F*(w*u + v))) = D*(B*(F*t))
  calc
    _ = h*G*(B*C*u)*w + B*(D*F*v) := by
      linear_combination -(B*u*w) * hf
    _ = (h*G*q + B*r)*l := by
      rw [← h₁, ← h₂, hw]
      ring
    _ = _ := by
      rw [← ht]
      linear_combination D * h₃

/-- A coefficient represented in the y-chart is normalized by a unit v.
For the first-order fractions the pole frame is (xy)⁻¹. -/
theorem first_frame (v x y Y a b q : S) (hv : IsLeftRegular v)
    (hy : v*Y = y) (hq : v*q = a*y - b*x) :
    q*(x*y) = Y*x*(a*y - b*x) := by
  apply hv
  change v*(q*(x*y)) = v*(Y*x*(a*y - b*x))
  rw [← hq, ← hy]
  ring

/-- For the corrected fractions the pole frame is (xy)⁻². -/
theorem second_frame (v x y Y P q : S) (hv : IsLeftRegular v)
    (hy : v*Y = y) (hq : v^2*q = y*P) :
    q*(x*y)^2 = Y^2*(x*y)*(x*P) := by
  apply hv
  apply hv
  change v*(v*(q*(x*y)^2)) = v*(v*(Y^2*(x*y)*(x*P)))
  calc
    _ = (v^2*q)*(x*y)^2 := by ring
    _ = _ := by rw [hq, ← hy]; ring

/-- Agreement of the corrected fractions implies agreement of their
splittings, provided the old denominators are regular. -/
theorem split_cross (e A B C D U V X Y : R)
    (hB : IsLeftRegular B) (hD : IsLeftRegular D)
    (h : cross e A B C D = 0) (hi : A*V = U*B) (hj : C*Y = X*D) :
    cross e U V X Y = 0 := by
  apply hB
  apply hD
  change D*(B*cross e U V X Y) = D*(B*0)
  unfold cross at *
  linear_combination V*Y*h - e*D*Y*hi + B*V*hj

end HartshorneC.Ratios
