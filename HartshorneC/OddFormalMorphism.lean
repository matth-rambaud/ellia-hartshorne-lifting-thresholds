module

public import HartshorneC.OddFormalCompletion
public import HartshorneC.OddFormalWitt

/-!
# Pullback in formal Legendre coordinates

A pullback of affine coordinates which reduces to Frobenius induces the
corresponding substitution on the formal charts. Its action on the
formal differential is the power series chain rule.
-/

@[expose] public noncomputable section

namespace HartshorneC.OddLegendre.FormalChart

open PowerSeries

variable {R : Type*} [CommRing R] {k : Type*} [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] {red : R →+* k}

/-- The pullback of the centered target parameter as a series on the source. -/
def pulledParameter {param a param' : R} (s : FormalChart param a) (a' : R)
    (F : AffineRing param' →ₐ[R] AffineRing param) : PowerSeries R :=
  s.toPowerSeries (F (affineParameter param' a'))

omit [Fact p.Prime] in
theorem ExactPrimeReduction.hasSubst_of_map_eq_X_pow (hr : ExactPrimeReduction red p)
    (hp : p ≠ 0) {u : PowerSeries R} (hu : u.map red = PowerSeries.X ^ p) :
    PowerSeries.HasSubst u := by
  have hc : red (constantCoeff u) = 0 := by
    change constantCoeff (u.map red) = 0
    simp [hu, hp]
  obtain ⟨b, hb⟩ := (hr.kernel_eq_multiples _).mp hc
  refine ⟨2, ?_⟩
  change (constantCoeff u) ^ 2 = 0
  rw [hb, mul_pow, hr.prime_sq_eq_zero, zero_mul]

/-- A pullback of affine coordinates whose reductions agree with the relative
Frobenius acts by substitution in the formal charts. -/
theorem affineLift_subst (hr : ExactPrimeReduction red p) (hsurj : Function.Surjective red)
    (hp₂ : p ≠ 2) {param a : k} (c : FormalChart param a)
    {paramW aW paramW' aW' : R} (s : FormalChart paramW aW) (t : FormalChart paramW' aW')
    (ht : (t.y : PowerSeries R).map red = ((c.map (frobenius k p)).y : PowerSeries k))
    (F : AffineRing paramW' →ₐ[R] AffineRing paramW)
    (hu : (s.pulledParameter aW' F).map red = PowerSeries.X ^ p)
    (hy : (s.toPowerSeries (F (affineY paramW'))).map red = (c.y : PowerSeries k) ^ p) :
    ∃ hsub : HasSubst (s.pulledParameter aW' F),
      s.toPowerSeries.comp F = (substAlgHom hsub).comp t.toPowerSeries := by
  let u := s.pulledParameter aW' F
  have hsub : HasSubst u := ExactPrimeReduction.hasSubst_of_map_eq_X_pow p hr
    (Fact.out : p.Prime).ne_zero hu
  let ϕ := s.toPowerSeries.comp F
  let ψ := (substAlgHom hsub).comp t.toPowerSeries
  have hx : ϕ (affineX paramW') = ψ (affineX paramW') := by
    have hu' : ϕ (affineX paramW') - C aW' = u := by
      have hh : ϕ (affineParameter paramW' aW') = u := rfl
      simpa only [affineParameter, map_sub, AlgHom.commutes,
        show algebraMap R (PowerSeries R) = C from rfl] using hh
    change ϕ (affineX paramW') = substAlgHom hsub (t.toPowerSeries (affineX paramW'))
    rw [toPowerSeries_affineX, x, map_add, substAlgHom_X]
    have hC : substAlgHom hsub (C aW') = C aW' := (substAlgHom hsub).commutes aW'
    rw [hC, ← hu']
    ring
  let w := ϕ (affineY paramW')
  let v : PowerSeries R := ψ (affineY paramW')
  have hv : v.map red = (c.y : PowerSeries k) ^ p := by
    have hg := PowerSeries.map_subst hsub (h := red) (t.y : PowerSeries R)
    change ((t.y : PowerSeries R).subst u).map red =
      ((t.y : PowerSeries R).map red).subst (u.map red) at hg
    change (substAlgHom hsub (t.toPowerSeries (affineY paramW'))).map red = _
    rw [toPowerSeries_affineY, coe_substAlgHom, hg, hu, ht, frobenius_y]
  have hsq : w ^ 2 = v ^ 2 := by
    change ϕ (affineY paramW') ^ 2 = ψ (affineY paramW') ^ 2
    rw [← map_pow, ← map_pow, affineY_sq]
    simp only [map_mul, map_sub, map_one, AlgHom.commutes, hx]
  have hunit : IsUnit (w + v) := isUnit_iff_constantCoeff.mpr (hr.isUnit_of_ne_zero hsurj (by
    change constantCoeff (PowerSeries.map red (w + v)) ≠ 0
    have hw : w.map red = (c.y : PowerSeries k) ^ p := hy
    rw [map_add, hw, hv, map_add, ← two_mul]
    exact mul_ne_zero (two_ne_zero p hp₂) ((c.y.isUnit.pow p).map constantCoeff).ne_zero))
  have hz : (w - v) * (w + v) = 0 := calc
    _ = w ^ 2 - v ^ 2 := by ring
    _ = 0 := sub_eq_zero.mpr hsq
  have hzero : w - v = 0 := hunit.mul_right_cancel (by simpa only [zero_mul] using hz)
  exact ⟨hsub, affineAlgHom_ext hx (sub_eq_zero.mp hzero)⟩

omit [Fact p.Prime] [CharP k p] in
/-- The derivative of a pulled-back affine function is computed by the chain
rule in the charts, including when the constant term of the parameter lift
is nilpotent. -/
theorem derivative_pullback {param a param' a' : R} (s : FormalChart param a)
    (t : FormalChart param' a') (F : AffineRing param' →ₐ[R] AffineRing param)
    {u : PowerSeries R} {hu : HasSubst u}
    (hF : s.toPowerSeries.comp F = (substAlgHom hu).comp t.toPowerSeries)
    (z : AffineRing param') :
    derivative (s.toPowerSeries (F z)) = (derivative (t.toPowerSeries z)).subst u * derivative u := by
  have h := AlgHom.congr_fun hF z
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coe_substAlgHom] at h
  rw [h, derivative_subst hu]

/-- The pullback of the target chart differential is computed by evaluating
its inverse second coordinate at the pulled parameter and multiplying by
the derivative of that parameter. -/
theorem pullback_dx_div_y {param a param' a' : R} (s : FormalChart param a)
    (t : FormalChart param' a') (F : AffineRing param' →ₐ[R] AffineRing param)
    {u : PowerSeries R} {hu : HasSubst u}
    (hF : s.toPowerSeries.comp F = (substAlgHom hu).comp t.toPowerSeries) :
    ∃ Y : (PowerSeries R)ˣ,
      (Y : PowerSeries R) = s.toPowerSeries (F (affineY param')) ∧
      (↑Y⁻¹ : PowerSeries R) * derivative (s.toPowerSeries (F (affineX param'))) =
        (t.differential : PowerSeries R).subst u * derivative u := by
  let Y : (PowerSeries R)ˣ := Units.map (substAlgHom (R := R) hu).toRingHom.toMonoidHom t.y
  have hx := AlgHom.congr_fun hF (affineX param')
  rw [AlgHom.comp_apply, AlgHom.comp_apply, toPowerSeries_affineX, x, map_add, substAlgHom_X] at hx
  have hC : substAlgHom hu (C a') = C a' := (substAlgHom hu).commutes a'
  rw [hC] at hx
  have hy := AlgHom.congr_fun hF (affineY param')
  rw [AlgHom.comp_apply, AlgHom.comp_apply, toPowerSeries_affineY] at hy
  refine ⟨Y, hy.symm, ?_⟩
  rw [hx, map_add, derivative_C, zero_add, ← coe_substAlgHom hu]
  rfl

#print axioms affineLift_subst
#print axioms derivative_pullback
#print axioms pullback_dx_div_y

end HartshorneC.OddLegendre.FormalChart
