module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
Use the same numerator prescription on every open. This permits overlap
calculations at the nodes themselves. All identities are over commutative
rings, including rings with nilpotents in residue characteristic two.
-/

@[expose] public section

namespace HartshorneC.Ratios

variable {R : Type*} [CommRing R]

/-- Difference of two local fractions after clearing denominators. -/
def cross (e A B C D : R) : R := e * A * D - B * C

/-- In a frame where the two equations coincide modulo z, the coefficient
at the first step is the familiar alternating expression. -/
theorem first_cross (e v x y a b z X Y : R)
    (hx : v * e * X = x + z * a) (hy : v * Y = y + z * b) :
    v * cross e X Y x y = z * (a*y - b*x) := by
  unfold cross
  linear_combination y * hx - x * hy

/-- A regular multiple of the second-order coefficient. -/
def remainder (x y t a b u : R) : R := (a*b + u)*y - x*b^2 - 2*t*b

/-- Normalize by v and ve, where e changes the frame of the given line
bundle. The factor v²e changes the frame of the correction coefficient.
No inverses of either local equation are taken. -/
theorem second_cross (e v x y a b z X Y t T u : R)
    (hz : z^3 = 0)
    (hx : v * e * X = x + z * a) (hy : v * Y = y + z * b)
    (ht : v^2 * e * T - t + (a*y - b*x) = z*u) :
    v^2 * cross e (X*Y + z*T) (Y^2) (x*y + z*t) (y^2) =
      z^2 * (y * remainder x y t a b u) := by
  have ht' : v^2 * e * T = t - a*y + b*x + z*u := by
    linear_combination ht
  calc
    _ = ((v*e*X)*(v*Y) + z*(v^2*e*T))*y^2 - (v*Y)^2*(x*y + z*t) := by
      unfold cross
      ring
    _ = _ := by
      rw [hx, hy, ht']
      unfold remainder
      linear_combination -(b^2*t) * hz

/-- The coefficient of the second discrepancy in the (xy)⁻² frame is
x times the remainder. The two restrictions are the difference of the
pairs (0,−T²), expressed in the same frame. -/
theorem branch_values (x y t a b u w T : R) (ht : w*T - t + (a*y - b*x) = 0) :
    x ∣ x * remainder x y t a b u ∧
    y ∣ x * remainder x y t a b u - (-(w*T)^2 - (-t^2)) := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  have ht' : w*T = t - a*y + b*x := by linear_combination ht
  rw [ht']
  unfold remainder
  exact ⟨x*u - x*a*b - 2*a*t + a^2*y, by ring⟩

/-- Once a correction vanishes at a reduced node one can express the
corrected fraction by a pair of honest equations modulo the next power. -/
theorem split_correction (x y t a b z : R)
    (hz : z^2 = 0) (ht : z*(t - (a*y + b*x)) = 0) :
    (x*y + z*t)*(y - z*b) = (x + z*a)*y^2 := by
  linear_combination y * ht - (b*t) * hz

end HartshorneC.Ratios
