module

public import HartshorneC.OddFormalSquareRoot
public import HartshorneC.OddLegendrePowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Formal coordinates on a Legendre curve

At a point where the Legendre cubic is nonzero, the unit series for the
second coordinate is determined by its constant term. Frobenius acts on the
charts by raising both coordinates to the (p)th power.
-/

@[expose] public noncomputable section

open scoped Polynomial

namespace HartshorneC.OddLegendre

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The right-hand side of the Legendre equation in the parameter (t=x-a). -/
def translatedCubic (param a : R) : PowerSeries R :=
  (C a + X) * (C a + X - 1) * (C a + X - C param)

theorem translatedCubic_eq (param a : R) :
    translatedCubic param a = ↑((cubic param).comp (Polynomial.X + Polynomial.C a)) := by
  simp [translatedCubic, cubic, add_comm]

@[simp] theorem constantCoeff_translatedCubic (param a : R) :
    (translatedCubic param a).constantCoeff = (cubic param).eval a := by
  simp [translatedCubic, cubic]

@[simp] theorem map_translatedCubic (f : R →+* S) (param a : R) :
    (translatedCubic param a).map f = translatedCubic (f param) (f a) := by
  simp [translatedCubic]

/-- The two formal coordinates (x=a+t), (y=y(t)) on a nonbranch Legendre chart. -/
structure FormalChart (param a : R) where
  y : (PowerSeries R)ˣ
  square_eq : (y : PowerSeries R) ^ 2 = translatedCubic param a

namespace FormalChart

variable {param a : R}

/-- The first coordinate of the formal chart. -/
def x (_c : FormalChart param a) : PowerSeries R := C a + X

/-- The coefficient of (dt) in the differential (dx/y). -/
def differential (c : FormalChart param a) : (PowerSeries R)ˣ := c.y⁻¹

/-- A formal chart based at a prescribed second coordinate. -/
theorem exists_const_eq (b : R) (hb : b ^ 2 = (cubic param).eval a)
    (h₂ : IsUnit (2 : R)) (hbu : IsUnit b) :
    ∃ c : FormalChart param a, (c.y : PowerSeries R).constantCoeff = b := by
  obtain ⟨y, ⟨hy₀, hy⟩, _⟩ := existsUnique_square_root (translatedCubic param a) b
    (by simpa using hb) (h₂.mul hbu)
  let hu : IsUnit y := isUnit_iff_constantCoeff.mpr (hy₀ ▸ hbu)
  exact ⟨⟨hu.unit, by simpa only [IsUnit.unit_spec] using hy⟩, by simpa only [IsUnit.unit_spec]⟩

/-- Coefficientwise change of ring for a formal Legendre chart. -/
def map (f : R →+* S) (c : FormalChart param a) : FormalChart (f param) (f a) where
  y := Units.map (PowerSeries.map f) c.y
  square_eq := by
    change (PowerSeries.map f (c.y : PowerSeries R)) ^ 2 = _
    rw [← map_pow, c.square_eq, map_translatedCubic]

@[simp] theorem map_y (f : R →+* S) (c : FormalChart param a) :
    ((c.map f).y : PowerSeries S) = (c.y : PowerSeries R).map f := rfl

@[simp] theorem map_x (f : R →+* S) (c : FormalChart param a) :
    (c.x).map f = (c.map f).x := by simp [x]

variable {k : Type*} [Field k]

/-- On the base field the formal differential uses the field-valued inverse
operation on series. -/
theorem differential_eq_inv {param a : k} (c : FormalChart param a) :
    (c.differential : PowerSeries k) = (c.y : PowerSeries k)⁻¹ := by
  apply Units.inv_eq_of_mul_eq_one_right
  exact PowerSeries.mul_inv_cancel _ (c.y.isUnit.map constantCoeff).ne_zero

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
theorem two_ne_zero (hp₂ : p ≠ 2) : (2 : k) ≠ 0 :=
  Ring.two_ne_zero (R := k) (by rwa [ringChar.eq k p])

omit [Fact p.Prime] in
/-- An algebraically closed field of odd characteristic supplies a nonbranch
base point and the corresponding formal chart for every Legendre parameter. -/
theorem exists_chart [IsAlgClosed k] (hp₂ : p ≠ 2) (param : k) :
    ∃ a : k, Nonempty (FormalChart param a) := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, param} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have hc : (cubic param).eval a ≠ 0 := by
    simpa [cubic] using mul_ne_zero (mul_ne_zero ha.1 (sub_ne_zero.mpr ha.2.1))
      (sub_ne_zero.mpr ha.2.2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq ((cubic param).eval a) zero_lt_two
  have hbu : b ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hb.symm)
  obtain ⟨c, _⟩ := exists_const_eq b hb (isUnit_iff_ne_zero.mpr (two_ne_zero p hp₂))
    (isUnit_iff_ne_zero.mpr hbu)
  exact ⟨a, ⟨c⟩⟩

/-- Relative Frobenius takes the second coordinate on the twisted chart to the
(p)th power of the original second coordinate. -/
theorem frobenius_y {param a : k} (c : FormalChart param a) :
    ((c.map (frobenius k p)).y : PowerSeries k).subst (X ^ p : PowerSeries k) =
      (c.y : PowerSeries k) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [map_y, ← PowerSeries.expand_apply p hp, ← PowerSeries.map_expand]
  exact PowerSeries.map_frobenius_expand p hp

/-- Relative Frobenius acts on the centered parameter by (t \mapsto t^p). -/
theorem frobenius_x {param a : k} (c : FormalChart param a) :
    (c.map (frobenius k p)).x.subst (X ^ p : PowerSeries k) = c.x ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_x, ← PowerSeries.expand_apply p hp, ← PowerSeries.map_expand]
  exact PowerSeries.map_frobenius_expand p hp

end FormalChart

#print axioms FormalChart.exists_chart
#print axioms FormalChart.frobenius_y

end HartshorneC.OddLegendre
