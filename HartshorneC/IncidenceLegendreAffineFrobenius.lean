module

public import HartshorneC.IncidenceLegendreChart
public import HartshorneC.IncidenceLegendreFrobenius

/-!
# Relative Frobenius on the affine Legendre equation

The relative Frobenius on the projective curve restricts to the affine
coordinate map that fixes constants and sends x and y to their p-th powers.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open Stacks.Frobenius
open scoped Polynomial Polynomial.Bivariate

namespace HartshorneC.IncidenceLegendre

universe u

private theorem affineConstant_eq_of_C {R : Type u} [CommRing R] (param a : R) :
    algebraMap R (curve param).toAffine.CoordinateRing a =
      AdjoinRoot.of (curve param).toAffine.polynomial (Polynomial.C a) := by
  rw [algebraMap_coordinateRing, AdjoinRoot.mk_C]

private theorem eval₂_legendre {R A : Type u} [CommRing R] [CommRing A] (param : R)
    (i : R[X] →+* A) (y : A) :
    (curve param).toAffine.polynomial.eval₂ i y =
      y ^ 2 - i Polynomial.X * (i Polynomial.X - 1) *
        (i Polynomial.X - i (Polynomial.C param)) := by
  rw [affine_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp [OddLegendre.cubic]

theorem affine_relation {R : Type u} [CommRing R] (param : R) :
    affineY param ^ 2 =
      affineX param * (affineX param - 1) *
        (affineX param - algebraMap R (curve param).toAffine.CoordinateRing param) := by
  have h := AdjoinRoot.eval₂_root (curve param).toAffine.polynomial
  rw [eval₂_legendre] at h
  rw [affineConstant_eq_of_C]
  exact sub_eq_zero.mp h

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

instance affineRing_charP (param : k) : CharP (curve param).toAffine.CoordinateRing p :=
  charP_of_injective_algebraMap' k p

theorem eval_affineFrobenius (param : k) :
    (curve (frobenius k p param)).toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (algebraMap k (curve param).toAffine.CoordinateRing) (affineX param ^ p))
      (affineY param ^ p) = 0 := by
  rw [eval₂_legendre]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
  apply sub_eq_zero.mpr
  rw [frobenius_def, map_pow]
  have h := congrArg (frobenius (curve param).toAffine.CoordinateRing p) (affine_relation param)
  simpa only [map_pow, map_mul, map_sub, map_one, frobenius_def] using h

/-- Pullback of affine coordinates along the relative Frobenius. -/
def affineFrobenius (param : k) : affineRing (frobenius k p param) ⟶ affineRing param :=
  CommRingCat.ofHom (AdjoinRoot.lift
    (Polynomial.eval₂RingHom (algebraMap k (curve param).toAffine.CoordinateRing) (affineX param ^ p))
    (affineY param ^ p) (eval_affineFrobenius p param))

@[simp]
theorem affineFrobenius_x (param : k) :
    affineFrobenius p param (affineX (frobenius k p param)) = affineX param ^ p := by
  change AdjoinRoot.lift _ _ (eval_affineFrobenius p param) (AdjoinRoot.of _ Polynomial.X) = _
  rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

@[simp]
theorem affineFrobenius_y (param : k) :
    affineFrobenius p param (affineY (frobenius k p param)) = affineY param ^ p :=
  AdjoinRoot.lift_root (eval_affineFrobenius p param)

@[simp]
theorem affineFrobenius_constants (param a : k) :
    affineFrobenius p param (algebraMap k (curve (frobenius k p param)).toAffine.CoordinateRing a) =
      algebraMap k (curve param).toAffine.CoordinateRing a := by
  rw [affineConstant_eq_of_C (frobenius k p param)]
  change AdjoinRoot.lift _ _ (eval_affineFrobenius p param) (AdjoinRoot.of _ (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem affineRing_hom_ext {R : Type u} [CommRing R] {param : R} {A : CommRingCat.{u}}
    {f g : affineRing param ⟶ A}
    (hC : ∀ a, f (algebraMap R (curve param).toAffine.CoordinateRing a) =
      g (algebraMap R (curve param).toAffine.CoordinateRing a))
    (hX : f (affineX param) = g (affineX param))
    (hY : f (affineY param) = g (affineY param)) : f = g := by
  apply CommRingCat.hom_ext
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) hX) hY
  change f (AdjoinRoot.of _ (Polynomial.C a)) = g (AdjoinRoot.of _ (Polynomial.C a))
  rw [← affineConstant_eq_of_C param a]
  exact hC a

theorem affineMap_comp_affineFrobenius (param : k) :
    affineMap (frobenius k p) param ≫ affineFrobenius p param =
      CommRingCat.ofHom (frobenius (affineRing param) p) := by
  apply affineRing_hom_ext
  · intro a
    rw [CommRingCat.comp_apply, affineMap_constants, affineFrobenius_constants]
    change (algebraMap k (curve param).toAffine.CoordinateRing) (a ^ p) =
      (algebraMap k (curve param).toAffine.CoordinateRing a) ^ p
    rw [map_pow]
  · rw [CommRingCat.comp_apply, affineMap_x, affineFrobenius_x]
    rfl
  · rw [CommRingCat.comp_apply, affineMap_y, affineFrobenius_y]
    rfl

theorem affineFrobenius_comp_algebraMap (param : k) :
    CommRingCat.ofHom (algebraMap k (curve (frobenius k p param)).toAffine.CoordinateRing) ≫
      affineFrobenius p param =
      CommRingCat.ofHom (algebraMap k (curve param).toAffine.CoordinateRing) := by
  ext a
  exact affineFrobenius_constants p param a

/-- On the affine chart of the Legendre curve, the relative Frobenius is the
morphism of the explicit p-th-power coordinate map. -/
theorem affineChart_relativeFrobenius (param : k) :
    affineChart param ≫ relativeFrobenius p param =
      Spec.map (affineFrobenius p param) ≫ affineChart (frobenius k p param) := by
  apply (isPullback_absoluteFrobenius p param).hom_ext
  · rw [Category.assoc, relativeFrobenius_mapFamily, Category.assoc, affineChart_mapFamily,
      ← Spec.map_comp_assoc, affineMap_comp_affineFrobenius, specMap_frobenius]
    exact (absoluteFrobenius_naturality (affineChart param) p
      (isInCharacteristic_spec _ p) _).symm
  · rw [Category.assoc, relativeFrobenius_projection, affineChart_projection,
      Category.assoc, affineChart_projection, ← Spec.map_comp, affineFrobenius_comp_algebraMap]

#print axioms affine_relation
#print axioms affineFrobenius_x
#print axioms affineFrobenius_y
#print axioms affineChart_relativeFrobenius

end HartshorneC.IncidenceLegendre
