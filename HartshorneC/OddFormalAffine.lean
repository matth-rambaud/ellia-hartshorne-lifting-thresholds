module

public import HartshorneC.OddFormalChart
public import HartshorneC.IncidenceLegendreChart

/-!
# The coordinate-ring map of a formal Legendre chart
-/

@[expose] public noncomputable section

open scoped Polynomial Polynomial.Bivariate

namespace HartshorneC.OddLegendre.FormalChart

open PowerSeries

variable {R : Type*} [CommRing R] {param a : R}

/-- The affine coordinate ring of the Legendre equation. -/
abbrev AffineRing (param : R) := (IncidenceLegendre.curve param).toAffine.CoordinateRing

local notation "eqn" => WeierstrassCurve.Affine.polynomial

private theorem eval₂_legendre {S : Type*} [CommRing S] (i : R[X] →+* S) (y : S) :
    (eqn (IncidenceLegendre.curve param).toAffine).eval₂ i y =
      y ^ 2 - i Polynomial.X * (i Polynomial.X - 1) *
        (i Polynomial.X - i (Polynomial.C param)) := by
  rw [IncidenceLegendre.affine_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp [cubic]

/-- The first coordinate in the affine coordinate ring. -/
abbrev affineX (param : R) : AffineRing param := IncidenceLegendre.affineX param

/-- The second coordinate in the affine coordinate ring. -/
abbrev affineY (param : R) : AffineRing param := IncidenceLegendre.affineY param

/-- The map from the Legendre affine coordinate ring to the series chart. -/
def toPowerSeries (chart : FormalChart param a) : AffineRing param →ₐ[R] PowerSeries R :=
  AdjoinRoot.liftAlgHom (eqn (IncidenceLegendre.curve param).toAffine)
    (Polynomial.aeval chart.x) (chart.y : PowerSeries R) (by
    rw [eval₂_legendre]
    simp only [AlgHom.coe_toRingHom, Polynomial.aeval_X, Polynomial.aeval_C]
    change (chart.y : PowerSeries R) ^ 2 - translatedCubic param a = 0
    exact sub_eq_zero.mpr chart.square_eq)

@[simp] theorem toPowerSeries_affineX (chart : FormalChart param a) :
    chart.toPowerSeries (affineX param) = chart.x := by
  simp [toPowerSeries, affineX]

@[simp] theorem toPowerSeries_affineY (chart : FormalChart param a) :
    chart.toPowerSeries (affineY param) = (chart.y : PowerSeries R) := by
  simp [toPowerSeries, affineY]

theorem affineY_sq (param : R) :
    affineY param ^ 2 = affineX param * (affineX param - 1) *
      (affineX param - algebraMap R (AffineRing param) param) := by
  have h := AdjoinRoot.eval₂_root (eqn (IncidenceLegendre.curve param).toAffine)
  rw [eval₂_legendre] at h
  exact sub_eq_zero.mp h

/-- Algebra maps out of the affine coordinate ring are determined by the two
affine coordinates. -/
theorem affineAlgHom_ext {S : Type*} [CommRing S] [Algebra R S] {g h : AffineRing param →ₐ[R] S}
    (hx : g (affineX param) = h (affineX param))
    (hy : g (affineY param) = h (affineY param)) : g = h :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy

#print axioms toPowerSeries
#print axioms affineAlgHom_ext

end HartshorneC.OddLegendre.FormalChart
