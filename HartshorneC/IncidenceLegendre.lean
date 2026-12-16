module

public import HartshorneC.OddLegendre
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyElliptic

/-!
# Legendre curves as pointed schemes

The Legendre equation gives a proper smooth elliptic family whenever two, the
parameter, and the parameter minus one are units. Its projective model and
section at infinity commute with change of coefficients.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ModuliEllipticCurves
open scoped Polynomial Polynomial.Bivariate

namespace HartshorneC.IncidenceLegendre

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The Weierstrass coefficients of the Legendre equation y² = x(x − 1)(x − λ). -/
def curve (param : R) : WeierstrassCurve R :=
  ⟨0, -(1 + param), 0, param, 0⟩

theorem affine_polynomial (param : R) :
    (curve param).toAffine.polynomial =
      Y ^ 2 - Polynomial.C (OddLegendre.cubic param) := by
  rw [WeierstrassCurve.Affine.polynomial]
  simp only [curve, map_zero, zero_mul, add_zero]
  apply congrArg (fun q : R[X] => Y ^ 2 - Polynomial.C q)
  simp only [OddLegendre.cubic, map_neg, map_add, map_one]
  ring

theorem projective_polynomial (param : R) :
    Weierstrass.cubicOf (curve param) =
      let x : MvPolynomial (Fin 3) R := MvPolynomial.X 0
      let y : MvPolynomial (Fin 3) R := MvPolynomial.X 1
      let z : MvPolynomial (Fin 3) R := MvPolynomial.X 2
      y ^ 2 * z - x * (x - z) * (x - MvPolynomial.C param * z) := by
  simp only [Weierstrass.cubicOf, WeierstrassCurve.Projective.polynomial, curve,
    map_zero, map_neg, map_add, map_one, zero_mul, add_zero]
  ring

theorem discriminant (param : R) :
    (curve param).Δ = (2 : R) ^ 4 * param ^ 2 * (param - 1) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve]
  ring

theorem isUnit_discriminant (param : R) (h₂ : IsUnit (2 : R))
    (h₀ : IsUnit param) (h₁ : IsUnit (param - 1)) : IsUnit (curve param).Δ := by
  rw [discriminant]
  exact ((h₂.pow 4).mul (h₀.pow 2)).mul (h₁.pow 2)

/-- The Legendre plane cubic, pointed at infinity. -/
abbrev family (param : R) := Weierstrass.familyOf (curve param)

theorem isElliptic_family (param : R) (h₂ : IsUnit (2 : R))
    (h₀ : IsUnit param) (h₁ : IsUnit (param - 1)) : (family param).IsElliptic := by
  let : (curve param).IsElliptic := ⟨isUnit_discriminant param h₂ h₀ h₁⟩
  exact Weierstrass.isElliptic_familyOf _

@[simp] theorem map_curve (f : R →+* S) (param : R) :
    (curve param).map f = curve (f param) := by
  ext <;> simp [curve]

private theorem projectionOf_eqToHom (C C' : WeierstrassCurve S) (h : C = C') :
    eqToHom (congrArg Weierstrass.projOf h) ≫ Weierstrass.projectionOf C' =
      Weierstrass.projectionOf C := by
  subst C'
  simp

/-- The map of Legendre cubics obtained by applying f to the coefficients. -/
def mapFamily (f : R →+* S) (param : R) : (family (f param)).total ⟶ (family param).total :=
  eqToHom (congrArg Weierstrass.projOf (map_curve f param).symm) ≫
    Weierstrass.mapMap (curve param) f

theorem isPullback_mapFamily (f : R →+* S) (param : R) :
    IsPullback (mapFamily f param) (family (f param)).map (family param).map
      (Spec.map (CommRingCat.ofHom f)) := by
  change IsPullback
    (eqToHom (congrArg Weierstrass.projOf (map_curve f param).symm) ≫
      Weierstrass.mapMap (curve param) f)
    (Weierstrass.projectionOf (curve (f param))) (Weierstrass.projectionOf (curve param))
    (Spec.map (CommRingCat.ofHom f))
  refine (Weierstrass.isPullback_mapMap (curve param) f).of_iso'
    (eqToIso (congrArg Weierstrass.projOf (map_curve f param).symm))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [eqToIso.hom]) ?_ (by simp) (by simp)
  · rw [eqToIso.hom, Iso.refl_hom, Category.comp_id]
    exact projectionOf_eqToHom _ _ (map_curve f param).symm

private theorem zeroOf_eqToHom (C C' : WeierstrassCurve S) (h : C = C') :
    Weierstrass.zeroOf C ≫ eqToHom (congrArg Weierstrass.projOf h) =
      Weierstrass.zeroOf C' := by
  subst C'
  simp

@[reassoc]
theorem zero_mapFamily (f : R →+* S) (param : R) :
    (family (f param)).zero ≫ mapFamily f param =
      Spec.map (CommRingCat.ofHom f) ≫ (family param).zero := by
  change Weierstrass.zeroOf (curve (f param)) ≫
      (eqToHom (congrArg Weierstrass.projOf (map_curve f param).symm) ≫
        Weierstrass.mapMap (curve param) f) =
    Spec.map (CommRingCat.ofHom f) ≫ Weierstrass.zeroOf (curve param)
  rw [← Category.assoc, zeroOf_eqToHom _ _ (map_curve f param).symm,
    Weierstrass.zeroOf_mapMap]

/-- The Cartesian comparison also identifies the sections at infinity. -/
def familyMapIso (f : R →+* S) (param : R) :
    FamilyIso ((family param).pullback (Spec.map (CommRingCat.ofHom f))) (family (f param)) := by
  change FamilyIso ((family param).pullback (Spec.map (CommRingCat.ofHom f)))
    (Weierstrass.familyOf (curve (f param)))
  rw [← map_curve f param]
  exact Weierstrass.familyOfMapIso (curve param) f

#print axioms affine_polynomial
#print axioms projective_polynomial
#print axioms isElliptic_family
#print axioms isPullback_mapFamily
#print axioms zero_mapFamily
#print axioms familyMapIso

end HartshorneC.IncidenceLegendre
