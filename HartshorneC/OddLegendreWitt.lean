module

public import HartshorneC.OddLegendreDivided
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Identities

/-!
# The formal Legendre obstruction over length-two Witt vectors

The length-two Witt ring of a perfect field has exact reduction by `p`. Thus
the calculation of the divided pullback of a formal differential applies over
this ring for every odd prime.
-/

@[expose] public noncomputable section

open scoped Polynomial

namespace HartshorneC.OddLegendre

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]

/-- The residue homomorphism of the length-two Witt ring. -/
def wittReduction : TruncatedWittVector p 2 k →+* k where
  toFun := TruncatedWittVector.coeff 0
  map_zero' := by simp
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := k) 2), WittVector.coeff_truncate]
    exact WittVector.one_coeff_zero p k
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 k x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 k y
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact map_mul (WittVector.constantCoeff (p := p) (R := k)) x y
  map_add' x y := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 k x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 k y
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact map_add (WittVector.constantCoeff (p := p) (R := k)) x y

theorem wittReduction_surjective : Function.Surjective (wittReduction p k) := by
  intro x
  exact ⟨TruncatedWittVector.mk 2 (fun _ => x), rfl⟩

variable [CharP k p]

private theorem coeff_zero_prime_mul (x : TruncatedWittVector p 2 k) :
    TruncatedWittVector.coeff 0 ((p : TruncatedWittVector p 2 k) * x) = 0 := by
  let trunc := WittVector.truncate (p := p) (R := k) 2
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 k x
  have hp : trunc p = p := map_natCast trunc p
  change TruncatedWittVector.coeff 0 ((p : TruncatedWittVector p 2 k) * trunc y) = 0
  rw [← hp, ← map_mul, mul_comm]
  exact WittVector.mul_charP_coeff_zero y

private theorem coeff_one_prime_mul (x : TruncatedWittVector p 2 k) :
    TruncatedWittVector.coeff 1 ((p : TruncatedWittVector p 2 k) * x) =
      (TruncatedWittVector.coeff 0 x) ^ p := by
  let trunc := WittVector.truncate (p := p) (R := k) 2
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 k x
  have hp : trunc p = p := map_natCast trunc p
  change TruncatedWittVector.coeff 1 ((p : TruncatedWittVector p 2 k) * trunc y) =
    (TruncatedWittVector.coeff 0 (trunc y)) ^ p
  rw [← hp, ← map_mul, mul_comm]
  exact WittVector.mul_charP_coeff_succ y 0

omit [Fact p.Prime] [Field k] [CharP k p] in
private theorem witt_ext {x y : TruncatedWittVector p 2 k}
    (h₀ : TruncatedWittVector.coeff 0 x = TruncatedWittVector.coeff 0 y)
    (h₁ : TruncatedWittVector.coeff 1 x = TruncatedWittVector.coeff 1 y) : x = y := by
  apply TruncatedWittVector.ext
  intro n
  fin_cases n
  · exact h₀
  · exact h₁

/-- Multiplication by `p` sends Witt coordinates `(a, b)` to `(0, a^p)`.
Perfection therefore gives both the image and the cancellation law required
for exact reduction. -/
theorem exactPrimeReduction_witt [PerfectRing k p] :
    ExactPrimeReduction (wittReduction p k) p := by
  constructor
  · intro x
    change TruncatedWittVector.coeff 0 x = 0 ↔ ∃ z, x = (p : TruncatedWittVector p 2 k) * z
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p)).surjective
        (TruncatedWittVector.coeff 1 x)
      let z : TruncatedWittVector p 2 k := TruncatedWittVector.mk 2 (fun _ => a)
      refine ⟨z, witt_ext p k ?_ ?_⟩
      · rw [coeff_zero_prime_mul, hx]
      · rw [coeff_one_prime_mul]
        exact ha.symm
    · rintro ⟨z, rfl⟩
      exact coeff_zero_prime_mul p k z
  · intro x z
    change (p : TruncatedWittVector p 2 k) * x = (p : TruncatedWittVector p 2 k) * z ↔
      TruncatedWittVector.coeff 0 x = TruncatedWittVector.coeff 0 z
    constructor
    · intro h
      have hh := congrArg (TruncatedWittVector.coeff 1) h
      rw [coeff_one_prime_mul, coeff_one_prime_mul] at hh
      exact (PerfectRing.bijective_frobenius (R := k) (p := p)).injective hh
    · intro h
      apply witt_ext p k
      · rw [coeff_zero_prime_mul, coeff_zero_prime_mul]
      · rw [coeff_one_prime_mul, coeff_one_prime_mul, h]

open PowerSeries

/-- For a Legendre parameter with vanishing coefficient, the divided pullback
along any lift of the Frobenius parameter over the length-two Witt ring exists
and cannot reduce to a scalar multiple of the local Legendre differential. -/
theorem exists_divided_pullback_witt [PerfectRing k p] (hp₂ : p ≠ 2)
    (param a : k) (hparam : (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (y : PowerSeries k) (hy₀ : y.constantCoeff ≠ 0)
    (hy : y ^ 2 = ↑((cubic param).comp (Polynomial.X + Polynomial.C a)))
    (g u : PowerSeries (TruncatedWittVector p 2 k)) (hg : IsUnit g)
    (hu : u.map (wittReduction p k) = X ^ p) :
    ∃ D : PowerSeries (TruncatedWittVector p 2 k),
      C (p : TruncatedWittVector p 2 k) * D = (g.subst u) * derivative u ∧
      ∀ c : k, D.map (wittReduction p k) ≠ C c * y⁻¹ := by
  have hp : p.Prime := Fact.out
  let red := wittReduction p k
  have hr := exactPrimeReduction_witt p k
  have hgc : red g.constantCoeff ≠ 0 := (hg.map (red.comp constantCoeff)).ne_zero
  obtain ⟨D, hD⟩ := exists_divided_pullback red p hr g u hu
  exact ⟨D, hD, divided_pullback_ne_legendre red p hp hp₂ hr g u D hu hgc hD param a hparam y hy₀ hy⟩

/-- Every odd prime admits a nonsingular Legendre parameter over an algebraically
closed field for which the formal divided Frobenius pullback over the length-two
Witt ring is incompatible with the local Legendre differential. -/
theorem exists_legendre_witt_formal_obstruction [IsAlgClosed k] (hp₂ : p ≠ 2) :
    ∃ param : k, param ≠ 0 ∧ param ≠ 1 ∧
      (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0 ∧
      ∀ (a : k) (y : PowerSeries k), y.constantCoeff ≠ 0 →
        y ^ 2 = ↑((cubic param).comp (Polynomial.X + Polynomial.C a)) →
        ∀ (g u : PowerSeries (TruncatedWittVector p 2 k)), IsUnit g →
          u.map (wittReduction p k) = X ^ p →
          ∃ D : PowerSeries (TruncatedWittVector p 2 k),
            C (p : TruncatedWittVector p 2 k) * D = (g.subst u) * derivative u ∧
            ∀ c : k, D.map (wittReduction p k) ≠ C c * y⁻¹ := by
  have hp : p.Prime := Fact.out
  let : ExpChar k p := .prime hp
  obtain ⟨param, hp₀, hp₁, hparam⟩ := exists_coeff_cubic_pow_eq_zero (k := k) p hp hp₂
  exact ⟨param, hp₀, hp₁, hparam, fun a y hy₀ hy g u hg hu =>
    exists_divided_pullback_witt p k hp₂ param a hparam y hy₀ hy g u hg hu⟩

#print axioms exactPrimeReduction_witt
#print axioms exists_divided_pullback_witt
#print axioms exists_legendre_witt_formal_obstruction

end HartshorneC.OddLegendre
