module

public import HartshorneC.LineFrames
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HartshorneC.LineFrame

variable {R : Type*} [CommRing R]

theorem skew_join {x y x' y' : R} (hx : IsUnit (x-x')) (hy : IsUnit (y-y')) :
    skew (join x y) (join x' y') := by
  intro s t u v h
  have hu : s = u := by simpa [atCoords, join] using congrFun h 1
  have hv : t = v := by simpa [atCoords, join] using congrFun h 3
  subst u v
  have hx' : s*x = s*x' := by simpa [atCoords, join] using congrFun h 0
  have hy' : t*y = t*y' := by simpa [atCoords, join] using congrFun h 2
  have hs : s = 0 := hx.mul_left_eq_zero.mp (by rw [mul_sub, hx', sub_self])
  have ht : t = 0 := hy.mul_left_eq_zero.mp (by rw [mul_sub, hy', sub_self])
  exact ⟨hs, ht, hs, ht⟩

theorem skew_star_join (x y : R) : skew star (join x y) := by
  intro s t u v h
  have hu : 0 = u := by simpa [atCoords, star, join] using congrFun h 1
  have hv : 0 = v := by simpa [atCoords, star, join] using congrFun h 3
  subst u v
  exact ⟨by simpa [atCoords, star, join] using congrFun h 0,
    by simpa [atCoords, star, join] using congrFun h 2, rfl, rfl⟩

theorem skew_graph {c d g c' d' g' : R} (hc : IsUnit (c-c')) (hg : IsUnit (g-g')) :
    skew (graph c d 0 g) (graph c' d' 0 g') := by
  intro s t u v h
  have hu : s = u := by simpa [atCoords, graph] using congrFun h 0
  have hv : t = v := by simpa [atCoords, graph] using congrFun h 1
  subst u v
  have he : t*g = t*g' := by simpa [atCoords, graph] using congrFun h 3
  have ht : t = 0 := hg.mul_left_eq_zero.mp (by rw [mul_sub, he, sub_self])
  subst t
  have hf : s*c = s*c' := by simpa [atCoords, graph] using congrFun h 2
  have hs : s = 0 := hc.mul_left_eq_zero.mp (by rw [mul_sub, hf, sub_self])
  exact ⟨hs, rfl, hs, rfl⟩

theorem skew_graph_axisU {c d g : R} (hc : IsUnit c) (hg : IsUnit g) :
    skew (graph c d 0 g) axisU := by
  intro s t u v h
  have ht : t = 0 := hg.mul_left_eq_zero.mp (by simpa [atCoords, graph, axisU] using congrFun h 3)
  subst t
  have hs : s = 0 := hc.mul_left_eq_zero.mp (by simpa [atCoords, graph, axisU] using congrFun h 2)
  subst s
  exact ⟨rfl, rfl, by simpa [atCoords, graph, axisU] using (congrFun h 0).symm,
    by simpa [atCoords, graph, axisU] using (congrFun h 1).symm⟩

theorem skew_graph_axisV (c d f g : R) : skew (graph c d f g) axisV := by
  intro s t u v h
  have hs : s = 0 := by simpa [atCoords, graph, axisV] using congrFun h 0
  have ht : t = 0 := by simpa [atCoords, graph, axisV] using congrFun h 1
  subst s t
  exact ⟨rfl, rfl, by simpa [atCoords, graph, axisV] using (congrFun h 2).symm,
    by simpa [atCoords, graph, axisV] using (congrFun h 3).symm⟩

theorem skew_axes : skew (axisU (R := R)) axisV := by
  intro s t u v h
  exact ⟨by simpa [atCoords, axisU, axisV] using congrFun h 0,
    by simpa [atCoords, axisU, axisV] using congrFun h 1,
    by simpa [atCoords, axisU, axisV] using (congrFun h 2).symm,
    by simpa [atCoords, axisU, axisV] using (congrFun h 3).symm⟩

theorem join_axes (x y : R) : crosses (join x y) axisU ∧ crosses (join x y) axisV := by
  constructor
  · refine ⟨1, 0, x, 1, .inl isUnit_one, ?_⟩
    ext i
    fin_cases i <;> simp [atCoords, join, axisU]
  · refine ⟨0, 1, y, 1, .inr isUnit_one, ?_⟩
    ext i
    fin_cases i <;> simp [atCoords, join, axisV]

theorem star_axes : crosses (star (R := R)) axisU ∧ crosses (star (R := R)) axisV := by
  constructor
  · refine ⟨1, 0, 1, 0, .inl isUnit_one, ?_⟩
    simp [atCoords, star, axisU]
  · refine ⟨0, 1, 1, 0, .inr isUnit_one, ?_⟩
    simp [atCoords, star, axisV]

end HartshorneC.LineFrame
