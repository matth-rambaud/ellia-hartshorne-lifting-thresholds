module

public import HartshorneC.IncidenceLegendre
public import HartshorneC.OddLegendreWitt
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Legendre curves over the length-two Witt ring

Every lift of a nonsingular parameter in odd characteristic gives a pointed
elliptic scheme over the Witt ring. The Cartesian identification of the
special fibre applies to both the Legendre curve and its Frobenius twist.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ModuliEllipticCurves
open scoped Polynomial

namespace HartshorneC.IncidenceLegendre

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- Two is a unit in the residue field in odd characteristic. -/
theorem isUnit_two (hp₂ : p ≠ 2) : IsUnit (2 : k) := by
  apply isUnit_iff_ne_zero.mpr
  change (↑(2 : ℕ) : k) ≠ 0
  intro h
  exact hp₂ ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff k p 2).mp h))

theorem isElliptic_family_field (hp₂ : p ≠ 2) (param : k)
    (h₀ : param ≠ 0) (h₁ : param ≠ 1) : (family param).IsElliptic :=
  isElliptic_family param (isUnit_two p k hp₂) (isUnit_iff_ne_zero.mpr h₀)
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h₁))

/-- The special fibre of a scheme over the length-two Witt ring is taken along
this closed immersion. -/
abbrev wittReductionSpec : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of W₂) :=
  Spec.map (CommRingCat.ofHom red)

omit [CharP k p] in
theorem isClosedImmersion_wittReductionSpec : IsClosedImmersion (wittReductionSpec p k) :=
  IsClosedImmersion.spec_of_surjective _ (OddLegendre.wittReduction_surjective p k)

theorem sq_eq_zero_of_wittReduction_eq_zero [PerfectRing k p] {x : W₂}
    (hx : red x = 0) : x ^ 2 = 0 := by
  have hr := OddLegendre.exactPrimeReduction_witt p k
  have hp : red (p : W₂) = 0 := by rw [map_natCast, CharP.cast_eq_zero k p]
  have hpp : (p : W₂) * p = 0 := by
    simpa only [map_zero, mul_zero] using (hr.mul_eq_iff (p : W₂) 0).mpr
      (hp.trans (map_zero red).symm)
  obtain ⟨z, rfl⟩ := (hr.kernel_eq_multiples x).mp hx
  rw [mul_pow, pow_two (p : W₂), hpp, zero_mul]

theorem isUnit_of_wittReduction_ne_zero [PerfectRing k p] {x : W₂}
    (hx : red x ≠ 0) : IsUnit x := by
  obtain ⟨z, hz⟩ := OddLegendre.wittReduction_surjective p k ((red x)⁻¹)
  have he : red (x * z - 1) = 0 := by
    rw [map_sub, map_mul, hz, map_one, mul_inv_cancel₀ hx, sub_self]
  have hn : IsNilpotent (x * z - 1) :=
    ⟨2, sq_eq_zero_of_wittReduction_eq_zero p k he⟩
  apply isUnit_of_mul_isUnit_left (y := z)
  simpa only [sub_add_cancel] using hn.isUnit_add_one

/-- For every lift of a nonsingular Legendre parameter, the same equation
gives an elliptic family over the length-two Witt ring. -/
theorem isElliptic_family_witt [PerfectRing k p] (hp₂ : p ≠ 2) (lifted : W₂)
    (h₀ : red lifted ≠ 0) (h₁ : red lifted ≠ 1) : (family lifted).IsElliptic := by
  refine isElliptic_family lifted (isUnit_of_wittReduction_ne_zero p k ?_)
    (isUnit_of_wittReduction_ne_zero p k h₀) (isUnit_of_wittReduction_ne_zero p k ?_)
  · rw [map_ofNat]
    exact (isUnit_two p k hp₂).ne_zero
  · rw [map_sub, map_one]
    exact sub_ne_zero.mpr h₁

omit [CharP k p] in
/-- The special Legendre family is the fibre of the Witt family, with its point
at infinity identified by the Cartesian comparison. -/
theorem isPullback_specialization (lifted : W₂) :
    IsPullback (mapFamily red lifted) (family (red lifted)).map (family lifted).map
      (wittReductionSpec p k) :=
  isPullback_mapFamily red lifted

/-- On the explicit equations the Frobenius twist has parameter λᵖ. -/
theorem isPullback_frobenius (param : k) :
    IsPullback (mapFamily (frobenius k p) param) (family (frobenius k p param)).map
      (family param).map (Spec.map (CommRingCat.ofHom (frobenius k p))) :=
  isPullback_mapFamily (frobenius k p) param

theorem isElliptic_family_frobenius (hp₂ : p ≠ 2) (param : k)
    (h₀ : param ≠ 0) (h₁ : param ≠ 1) : (family (param ^ p)).IsElliptic := by
  apply isElliptic_family_field p k hp₂ _ (pow_ne_zero _ h₀)
  intro h
  exact h₁ ((frobenius k p).injective (h.trans (map_one (frobenius k p)).symm))

/-- Every odd prime admits an elliptic Legendre family for which the formal
divided pullback is obstructed. Both it and its Frobenius twist have elliptic
lifts over the length-two Witt ring for all choices of lifted parameters. -/
theorem exists_legendre_elliptic_witt_formal_obstruction [IsAlgClosed k] (hp₂ : p ≠ 2) :
    ∃ param : k, (OddLegendre.cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0 ∧
      (family param).IsElliptic ∧ (family (param ^ p)).IsElliptic ∧
      (∀ lifted : W₂, red lifted = param → (family lifted).IsElliptic) ∧
      (∀ lifted : W₂, red lifted = param ^ p → (family lifted).IsElliptic) ∧
      ∀ (a : k) (y : PowerSeries k), y.constantCoeff ≠ 0 →
        y ^ 2 = ↑((OddLegendre.cubic param).comp (Polynomial.X + Polynomial.C a)) →
        ∀ (g t : PowerSeries W₂), IsUnit g → t.map red = PowerSeries.X ^ p →
          ∃ D : PowerSeries W₂,
            PowerSeries.C (p : W₂) * D = (g.subst t) * PowerSeries.derivative t ∧
            ∀ c : k, D.map red ≠ PowerSeries.C c * y⁻¹ := by
  obtain ⟨param, h₀, h₁, hcoeff, hobstruction⟩ :=
    OddLegendre.exists_legendre_witt_formal_obstruction p k hp₂
  have hp₁ : param ^ p ≠ 1 := by
    intro h
    exact h₁ ((frobenius k p).injective (h.trans (map_one (frobenius k p)).symm))
  refine ⟨param, hcoeff, isElliptic_family_field p k hp₂ param h₀ h₁,
    isElliptic_family_frobenius p k hp₂ param h₀ h₁, ?_, ?_, hobstruction⟩
  · intro lifted h
    exact isElliptic_family_witt p k hp₂ lifted (h ▸ h₀) (h ▸ h₁)
  · intro lifted h
    exact isElliptic_family_witt p k hp₂ lifted (h ▸ pow_ne_zero p h₀) (h ▸ hp₁)

#print axioms isElliptic_family_witt
#print axioms isPullback_specialization
#print axioms isPullback_frobenius
#print axioms exists_legendre_elliptic_witt_formal_obstruction

end HartshorneC.IncidenceLegendre
