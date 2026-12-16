module

public import HartshorneC.DivisorWittLocal
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

namespace HartshorneC.WittCurve

open scoped BigOperators

section rationalFunction

variable {k : Type*} [Field k] [CharP k 2] [PerfectRing k 2]

/-- Even and odd powers of the variable give the two squares of a polynomial
in characteristic two over a perfect field. -/
theorem polynomial_square_decomposition (f : Polynomial k) :
    ∃ a b : Polynomial k, f = a ^ 2 + Polynomial.X * b ^ 2 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, ha⟩ := hp
    obtain ⟨c, d, hc⟩ := hq
    refine ⟨a + c, b + d, ?_⟩
    rw [ha, hc, add_sq_of_charTwo, add_sq_of_charTwo]
    ring
  | monomial n c =>
    obtain ⟨r, hr⟩ := (PerfectRing.bijective_frobenius (R := k) (p := 2)).surjective c
    change r ^ 2 = c at hr
    let q : Polynomial k := Polynomial.C r * Polynomial.X ^ (n / 2)
    have hq : q ^ 2 = Polynomial.C c * Polynomial.X ^ (2 * (n / 2)) := by
      change (Polynomial.C r * Polynomial.X ^ (n / 2)) ^ 2 = _
      rw [mul_pow, ← map_pow, hr, ← pow_mul, mul_comm (n / 2) 2]
    by_cases h : n % 2 = 0
    · have he : 2 * (n / 2) = n := by omega
      refine ⟨q, 0, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, hq, he, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    · have ho : n = 2 * (n / 2) + 1 := by omega
      refine ⟨0, q, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, hq, zero_pow (by decide : 2 ≠ 0), zero_add]
      conv_lhs => rw [ho, pow_succ]
      ring

/-- Clearing a squared denominator extends the decomposition to the
rational function field. -/
theorem ratFunc_square_decomposition (r : RatFunc k) :
    ∃ a b : RatFunc k, r = a ^ 2 + RatFunc.X * b ^ 2 := by
  let φ := algebraMap (Polynomial k) (RatFunc k)
  obtain ⟨a, b, h⟩ := polynomial_square_decomposition (r.num * r.denom)
  have hd : φ r.denom ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero r)
  have hh := congrArg φ h
  simp only [φ, map_mul, map_add, map_pow, RatFunc.algebraMap_X] at hh
  refine ⟨φ a / φ r.denom, φ b / φ r.denom, ?_⟩
  calc
    r = φ r.num / φ r.denom := (RatFunc.num_div_denom r).symm
    _ = _ := by
      field_simp [hd]
      exact hh

end rationalFunction

section separableExtension

variable {F K : Type*} [Field F] [ExpChar F 2] [Field K] [CharP K 2]
variable [Algebra F K] [Algebra.IsSeparable F K] [FiniteDimensional F K]

/-- The basis obtained by squaring a basis of a finite separable extension
lets the base parameter decompose every element of the extension. -/
theorem square_decomposition_separable_extension (z : F)
    (hF : ∀ r : F, ∃ a b : F, r = a ^ 2 + z * b ^ 2) (r : K) :
    ∃ a b : K, r = a ^ 2 + algebraMap F K z * b ^ 2 := by
  classical
  let b := Module.finBasis F K
  let c := b.mapPowExpCharPowOfIsSeparable 2 1
  have hc (i : Fin (Module.finrank F K)) : c i = b i ^ 2 := by
    simp only [c, Module.Basis.mapPowExpCharPowOfIsSeparable, Module.Basis.mk_apply, pow_one]
  choose a0 a1 ha using fun i : Fin (Module.finrank F K) => hF (c.repr r i)
  let φ := algebraMap F K
  have ht (i : Fin (Module.finrank F K)) : c.repr r i • c i =
      (φ (a0 i) * b i) ^ 2 + φ z * (φ (a1 i) * b i) ^ 2 := by
    rw [Algebra.smul_def, ha i, hc i]
    simp only [φ, map_add, map_mul, map_pow]
    ring
  have sumSq (g : Fin (Module.finrank F K) → K) :
      (∑ i, g i) ^ 2 = ∑ i, g i ^ 2 := map_sum (frobenius K 2) g Finset.univ
  refine ⟨∑ i, φ (a0 i) * b i, ∑ i, φ (a1 i) * b i, ?_⟩
  calc
    r = ∑ i, c.repr r i • c i := (c.sum_repr r).symm
    _ = _ := by
      simp only [ht, sumSq, Finset.sum_add_distrib, Finset.mul_sum, φ]

end separableExtension

section normalRing

variable {R K : Type*} [CommRing R] [IsDomain R] [CharP R 2] [IsIntegrallyClosed R]
variable [Field K] [CharP K 2] [Algebra R K] [IsFractionRing R K]

/-- The function-field square roots of a regular function are regular.
Taking derivatives after clearing denominators avoids a separate
construction of the extended derivative on the fraction field. -/
theorem square_decomposition_of_normal_fraction_field (D : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (z r : R) (hz : D z = 1)
    (hK : ∀ x : K, ∃ a b : K, x = a ^ 2 + algebraMap R K z * b ^ 2) :
    ∃ a b : R, r = a ^ 2 + z * b ^ 2 := by
  let φ := algebraMap R K
  have hinj := IsFractionRing.injective R K
  obtain ⟨a, b, hr⟩ := hK (φ r)
  obtain ⟨ac, ad, had, rfl⟩ := IsFractionRing.div_surjective R a
  obtain ⟨bc, bd, hbd, rfl⟩ := IsFractionRing.div_surjective R b
  have hAd : φ ad ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors had
  have hBd : φ bd ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbd
  change φ r = (φ ac / φ ad) ^ 2 + φ z * (φ bc / φ bd) ^ 2 at hr
  have he : (ad * bd) ^ 2 * r = (ac * bd) ^ 2 + z * (bc * ad) ^ 2 := by
    apply hinj
    simp only [map_mul, map_pow, map_add]
    change (φ ad * φ bd) ^ 2 * φ r = (φ ac * φ bd) ^ 2 + φ z * (φ bc * φ ad) ^ 2
    rw [hr]
    field_simp [hAd, hBd]
  have hDeriv : (ad * bd) ^ 2 * D r = (bc * ad) ^ 2 := by
    have h := congrArg D he
    simpa only [leibniz, map_add, map_sq_of_charTwo D leibniz, hz,
      one_mul, zero_mul, mul_zero, zero_add, add_zero] using h
  have hB : (φ bc / φ bd) ^ 2 = φ (D r) := by
    have h := congrArg φ hDeriv
    simp only [map_mul, map_pow] at h
    calc
      _ = (φ (bc * ad)) ^ 2 / (φ (ad * bd)) ^ 2 := by
        simp only [map_mul]
        field_simp [hAd, hBd]
      _ = _ := by
        apply (div_eq_iff (pow_ne_zero 2 (by simpa only [φ, map_mul] using mul_ne_zero hAd hBd))).mpr
        simpa only [φ, map_mul, mul_comm] using h.symm
  have hA : (φ ac / φ ad) ^ 2 = φ (r + z * D r) := by
    simp only [φ, map_add, map_mul]
    change (φ ac / φ ad) ^ 2 = φ r + φ z * φ (D r)
    rw [← hB, hr]
    have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
    linear_combination -(φ z * (φ bc / φ bd) ^ 2) * htwo
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (by decide : 0 < 2) (by rw [hA]; exact isIntegral_algebraMap)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (by decide : 0 < 2) (by rw [hB]; exact isIntegral_algebraMap)
  refine ⟨a, b, hinj ?_⟩
  simp only [map_add, map_mul, map_pow, ha, hb]
  exact hr

/-- Over a perfect field, the normal parameter ring inherits its
square decomposition from a finite separable extension of `k(z)`. -/
theorem square_decomposition_of_separating_parameter {k : Type*} [Field k] [CharP k 2]
    [PerfectRing k 2] [Algebra (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K] (D : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y) (z r : R) (hz : D z = 1)
    (hX : algebraMap (RatFunc k) K RatFunc.X = algebraMap R K z) :
    ∃ a b : R, r = a ^ 2 + z * b ^ 2 := by
  apply square_decomposition_of_normal_fraction_field (K := K) D leibniz z r hz
  intro x
  rw [← hX]
  exact square_decomposition_separable_extension RatFunc.X ratFunc_square_decomposition x

/-- The separating parameter supplies both the section square roots and
the regular primitive, with no separate hypothesis about the kernel or
square of the chart derivative. -/
theorem exists_local_primitive_of_separating_parameter {k : Type*} [Field k] [CharP k 2]
    [PerfectRing k 2] [Algebra (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K] (D : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y) (z : R) (hz : D z = 1)
    (hX : algebraMap (RatFunc k) K RatFunc.X = algebraMap R K z)
    (f g : Fin 4 → R) (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (i j : Fin 4) (hij : i ≠ j) (hu : IsUnit (minor f (dRow D f) i j)) :
    ∃ (a b : Fin 4 → R) (ρ Az : R),
      (∀ i, f i = a i ^ 2 + z * b i ^ 2) ∧
      ComplementaryMinors f (dRow D f) g (dRow D g) ρ ∧
      quadratic f g ρ = Az ^ 2 + z * rootContraction g a b ^ 2 := by
  have hdecomp := fun r => square_decomposition_of_separating_parameter D leibniz z r hz hX
  have hderiv (r : R) : ∃ a b : R, r = a ^ 2 + z * b ^ 2 ∧ D r = b ^ 2 := by
    obtain ⟨a, b, hr⟩ := hdecomp r
    exact ⟨a, b, hr, by rw [hr, derivative_of_square_decomposition D leibniz z a b hz]⟩
  have hsquareZero (r : R) : D (D r) = 0 := by
    obtain ⟨_, b, _, hb⟩ := hderiv r
    rw [hb, map_sq_of_charTwo D leibniz]
  have hclosed (r : R) (hr : D r = 0) : ∃ a, r = a ^ 2 := by
    obtain ⟨a, _, he, hb⟩ := hderiv r
    rw [hr] at hb
    exact ⟨a, by rwa [← hb, mul_zero, add_zero] at he⟩
  choose a b hf using fun i => hdecomp (f i)
  obtain ⟨ρ, Az, hc, hq⟩ := exists_local_quadratic_primitive D leibniz hsquareZero
    hclosed z f g a b hz hf hfg hdfg i j hij hu
  exact ⟨a, b, ρ, Az, hf, hc, hq⟩

end normalRing

#print axioms ratFunc_square_decomposition
#print axioms square_decomposition_separable_extension
#print axioms square_decomposition_of_separating_parameter
#print axioms exists_local_primitive_of_separating_parameter

end HartshorneC.WittCurve
