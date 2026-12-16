module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two-column frames in homogeneous four-space. All crossing calculations
use primitive coordinates, so they also work on nonreduced local bases. -/

@[expose] public section

namespace HartshorneC

variable {R : Type*} [CommRing R]

structure LineFrame (R : Type*) where
  first : Fin 4 → R
  second : Fin 4 → R

namespace LineFrame

def atCoords (L : LineFrame R) (s t : R) : Fin 4 → R :=
  s • L.first + t • L.second

def independent (L : LineFrame R) : Prop :=
  ∀ s t : R, L.atCoords s t = 0 → s = 0 ∧ t = 0

def skew (A B : LineFrame R) : Prop :=
  ∀ s t u v : R, A.atCoords s t = B.atCoords u v → s = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0

theorem skew.symm {A B : LineFrame R} (h : skew A B) : skew B A := by
  intro s t u v he
  obtain ⟨hu, hv, hs, ht⟩ := h u v s t he.symm
  exact ⟨hs, ht, hu, hv⟩

/-- A common projective point, primitive on the first frame. -/
def crosses (A B : LineFrame R) : Prop :=
  ∃ s t u v : R, (IsUnit s ∨ IsUnit t) ∧ A.atCoords s t = B.atCoords u v

def join (x y : R) : LineFrame R :=
  ⟨![x, 1, 0, 0], ![0, 0, y, 1]⟩

def star : LineFrame R :=
  ⟨![1, 0, 0, 0], ![0, 0, 1, 0]⟩

def axisU : LineFrame R :=
  ⟨![1, 0, 0, 0], ![0, 1, 0, 0]⟩

def axisV : LineFrame R :=
  ⟨![0, 0, 1, 0], ![0, 0, 0, 1]⟩

def graph (c d f g : R) : LineFrame R :=
  ⟨![1, 0, c, f], ![0, 1, d, g]⟩

theorem independent_join (x y : R) : independent (join x y) := by
  intro s t h
  exact ⟨by simpa [atCoords, join] using congrFun h 1,
    by simpa [atCoords, join] using congrFun h 3⟩

theorem independent_star : independent (star (R := R)) := by
  intro s t h
  exact ⟨by simpa [atCoords, star] using congrFun h 0,
    by simpa [atCoords, star] using congrFun h 2⟩

theorem independent_graph (c d f g : R) : independent (graph c d f g) := by
  intro s t h
  exact ⟨by simpa [atCoords, graph] using congrFun h 0,
    by simpa [atCoords, graph] using congrFun h 1⟩

theorem star_crosses_graph_iff (c d f g : R) : crosses star (graph c d f g) ↔ f = 0 := by
  constructor
  · rintro ⟨s,t,u,v,hu,h⟩
    have hu' : s = u := by simpa [atCoords, star, graph] using congrFun h 0
    have hv : 0 = v := by simpa [atCoords, star, graph] using congrFun h 1
    subst u v
    have ht : t = s*c := by simpa [atCoords, star, graph] using congrFun h 2
    have hf : 0 = s*f := by simpa [atCoords, star, graph] using congrFun h 3
    subst t
    have hs : IsUnit s := hu.elim id fun hsc => isUnit_of_mul_isUnit_left hsc
    exact hs.mul_right_eq_zero.mp hf.symm
  · rintro rfl
    refine ⟨1, c, 1, 0, .inl isUnit_one, ?_⟩
    ext i
    fin_cases i <;> simp [atCoords, star, graph]

theorem join_crosses_graph_iff (x y c d g : R) :
    crosses (join x y) (graph c d 0 g) ↔ g * y = c * x + d := by
  constructor
  · rintro ⟨s,t,u,v,hst,h⟩
    have hu : s*x = u := by simpa [atCoords, join, graph] using congrFun h 0
    have hv : s = v := by simpa [atCoords, join, graph] using congrFun h 1
    subst u v
    have ht : t = s*g := by simpa [atCoords, join, graph] using congrFun h 3
    subst t
    have hs : IsUnit s := hst.elim id fun hsg => isUnit_of_mul_isUnit_left hsg
    have he : s*g*y = s*x*c + s*d := by
      simpa [atCoords, join, graph] using congrFun h 2
    apply hs.mul_right_inj.mp
    linear_combination he
  · intro h
    refine ⟨1, g, x, 1, .inl isUnit_one, ?_⟩
    ext i
    fin_cases i <;> simp [atCoords, join, graph, h, mul_comm x c]

theorem join_crosses_scaled_graph_iff (x y a b l : R) (hl : IsUnit l) :
    crosses (join x y) (graph (l*a) (l*b) 0 l) ↔ y = a*x + b := by
  rw [join_crosses_graph_iff, mul_assoc, ← mul_add]
  exact hl.mul_right_inj

theorem affine_equation_of_crossings {x y c d f g : R} (hg : IsUnit g)
    (hstar : crosses star (graph c d f g)) (h : crosses (join x y) (graph c d f g)) :
    y = (↑hg.unit⁻¹ * c) * x + ↑hg.unit⁻¹ * d := by
  have hf := (star_crosses_graph_iff _ _ _ _).mp hstar
  subst f
  have e := (join_crosses_graph_iff _ _ _ _ _).mp h
  have inv : (↑hg.unit⁻¹ : R) * g = 1 := hg.unit.inv_val
  linear_combination (↑hg.unit⁻¹ : R) * e - y * inv

end LineFrame
end HartshorneC
