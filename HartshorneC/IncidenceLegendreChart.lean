module

public import HartshorneC.IncidenceLegendre
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassCubicFromSections

/-!
# The affine chart of a Legendre curve under change of coefficients
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped Polynomial Polynomial.Bivariate

namespace HartshorneC.IncidenceLegendre

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

local notation "coordMap" => WeierstrassCurve.Affine.CoordinateRing.map

private theorem mapHom_coordOf (W : WeierstrassCurve R) (f : R →+* S) (i : Fin 3) :
    mapHom W f (coordOf W i) = coordOf (W.map f) i := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.X i)) = _
  rw [MvPolynomial.map_X]

private theorem mapHom_algebraMap (W : WeierstrassCurve R) (f : R →+* S) (a : R) :
    mapHom W f (algebraMap R _ a) = algebraMap S _ (f a) := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.C a)) = _
  rw [MvPolynomial.map_C]
  rfl

private theorem affineChartHom_algebraMap (W : WeierstrassCurve R) (a : R) :
    affineChartHom W (algebraMap R _ a) = algebraMap R _ a := by
  rw [algebraMap_coordRingOf, affineChartHom, coordLift_mk, MvPolynomial.eval₂_C]

private theorem coordMap_affineChartHom (W : WeierstrassCurve R) (f : R →+* S) :
    (affineChartHom (W.map f)).comp
      (mapHom W f : coordRingOf W →+* coordRingOf (W.map f)) =
      (coordMap W f).comp (affineChartHom W) := by
  refine coordRingOf_ringHom_ext W (fun a => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply]
    change affineChartHom (W.map f) (mapHom W f (algebraMap R _ a)) =
      coordMap W f (affineChartHom W (algebraMap R _ a))
    rw [mapHom_algebraMap, affineChartHom_algebraMap, affineChartHom_algebraMap,
      algebraMap_coordinateRing, algebraMap_coordinateRing]
    rw [WeierstrassCurve.Affine.CoordinateRing.map_mk, Polynomial.map_C]
    change (AdjoinRoot.mk _ (Polynomial.C (Polynomial.C (f a)))) =
      AdjoinRoot.mk (W.map f).toAffine.polynomial (Polynomial.C ((Polynomial.C a).map f))
    rw [Polynomial.map_C]
  · simp only [RingHom.comp_apply]
    change affineChartHom (W.map f) (mapHom W f (coordOf W i)) =
      coordMap W f (affineChartHom W (coordOf W i))
    rw [mapHom_coordOf]
    fin_cases i
    · simp [affineChartHom, coordLift_mk]
      change AdjoinRoot.mk (W.map f).toAffine.polynomial (Polynomial.C Polynomial.X) =
        coordMap W f (AdjoinRoot.mk W.toAffine.polynomial (Polynomial.C Polynomial.X))
      rw [WeierstrassCurve.Affine.CoordinateRing.map_mk, Polynomial.map_C]
      change _ = AdjoinRoot.mk (W.map f).toAffine.polynomial
        (Polynomial.C ((Polynomial.X : R[X]).map f))
      rw [Polynomial.map_X]
    · simp [affineChartHom, coordLift_mk]
      change AdjoinRoot.mk (W.map f).toAffine.polynomial Polynomial.X =
        coordMap W f (AdjoinRoot.mk W.toAffine.polynomial Polynomial.X)
      rw [WeierstrassCurve.Affine.CoordinateRing.map_mk, Polynomial.map_X]
    · simp [affineChartHom, coordLift_mk]

private theorem specPoint_mapMap (W : WeierstrassCurve R) (f : R →+* S)
    {A : Type u} [CommRing A] (κ : coordRingOf (W.map f) →+* A) (hκ)
    (hκf) :
    specPoint (W.map f) κ hκ ≫ mapMap W f =
      specPoint W (κ.comp (mapHom W f : coordRingOf W →+* coordRingOf (W.map f))) hκf := by
  unfold specPoint
  exact fromOfGlobalSections_comp_mapMap (C := W) f _ _ _

/-- The coefficient map on affine coordinate rings induces the restriction of
the projective change-of-coefficients morphism to the chart Z ≠ 0. -/
theorem chartZ_mapMap (W : WeierstrassCurve R) (f : R →+* S) :
    chartZ (W.map f) ≫ mapMap W f = Spec.map (CommRingCat.ofHom (coordMap W f)) ≫ chartZ W := by
  have hL : (HomogeneousIdeal.irrelevant (gradingOf W)).toIdeal.map
      ((affineChartHom (W.map f)).comp
        (mapHom W f : coordRingOf W →+* coordRingOf (W.map f))) = ⊤ := by
    refine map_irrelevant_eq_top_of_isUnit W _ 2 ?_
    change IsUnit (affineChartHom (W.map f) (mapHom W f (coordOf W 2)))
    rw [mapHom_coordOf, affineChartHom_coordOf_two]
    exact isUnit_one
  have hR : (HomogeneousIdeal.irrelevant (gradingOf W)).toIdeal.map
      ((coordMap W f).comp (affineChartHom W)) = ⊤ := by
    rwa [coordMap_affineChartHom W f] at hL
  unfold chartZ
  rw [specPoint_mapMap W f _ _ hL, SpecMap_specPoint _ _ _ _ hR]
  exact specPoint_congr W (coordMap_affineChartHom W f) hL hR

/-- The coordinate ring of the affine chart of the Legendre curve. -/
abbrev affineRing (param : R) : CommRingCat.{u} :=
  CommRingCat.of (curve param).toAffine.CoordinateRing

/-- The affine chart with coordinates x and y, in the projective Legendre curve. -/
abbrev affineChart (param : R) : Spec (affineRing param) ⟶ (family param).total :=
  chartZ (curve param)

instance isOpenImmersion_affineChart (param : R) : IsOpenImmersion (affineChart param) :=
  (inferInstance : IsOpenImmersion (chartZ (curve param)))

/-- Change of coefficients on the affine chart with a specified target equation. -/
def chartCoeffMap (W : WeierstrassCurve R) (f : R →+* S) (W' : WeierstrassCurve S)
    (h : W.map f = W') : CommRingCat.of W.toAffine.CoordinateRing ⟶
      CommRingCat.of W'.toAffine.CoordinateRing :=
  CommRingCat.ofHom (coordMap W f) ≫
    eqToHom (congrArg (fun W : WeierstrassCurve S => CommRingCat.of W.toAffine.CoordinateRing)
      h)

/-- Change of coefficients on the affine chart. -/
def affineMap (f : R →+* S) (param : R) : affineRing param ⟶ affineRing (f param) :=
  chartCoeffMap (curve param) f (curve (f param)) (map_curve f param)

private theorem chartZ_eqToHom (W W' : WeierstrassCurve S) (h : W = W') :
    chartZ W' ≫ eqToHom (congrArg projOf h.symm) =
      Spec.map (eqToHom (congrArg (fun W : WeierstrassCurve S =>
        CommRingCat.of W.toAffine.CoordinateRing) h)) ≫ chartZ W := by
  subst W'
  simp

@[reassoc]
theorem affineChart_mapFamily (f : R →+* S) (param : R) :
    affineChart (f param) ≫ mapFamily f param =
      Spec.map (affineMap f param) ≫ affineChart param := by
  change chartZ (curve (f param)) ≫
      (eqToHom (congrArg projOf (map_curve f param).symm) ≫ mapMap (curve param) f) =
    Spec.map (affineMap f param) ≫ chartZ (curve param)
  rw [← Category.assoc, chartZ_eqToHom _ _ (map_curve f param), Category.assoc,
    chartZ_mapMap, ← Spec.map_comp_assoc]
  rfl

theorem affineChart_projection (param : R) :
    affineChart param ≫ (family param).map =
      Spec.map (CommRingCat.ofHom (algebraMap R (affineRing param))) :=
  chartZ_projectionOf (curve param)

private theorem mapMap_preimage_chartZ (W : WeierstrassCurve R) (f : R →+* S) :
    mapMap W f ⁻¹ᵁ (chartZ W).opensRange = (chartZ (W.map f)).opensRange := by
  rw [opensRange_chartZ, opensRange_chartZ]
  change (Proj.map (mapHom W f) (irrelevant_le_map_mapHom W f)) ⁻¹ᵁ
    (Proj.basicOpen (gradingOf W) (coordOf W 2)) =
      Proj.basicOpen (gradingOf (W.map f)) (coordOf (W.map f) 2)
  rw [Proj.map_preimage_basicOpen, mapHom_coordOf]

private theorem eqToHom_preimage_chartZ (W W' : WeierstrassCurve S) (h : W = W') :
    (eqToHom (congrArg projOf h)) ⁻¹ᵁ (chartZ W').opensRange = (chartZ W).opensRange := by
  subst W'
  simp

theorem mapFamily_preimage_affineChart (f : R →+* S) (param : R) :
    mapFamily f param ⁻¹ᵁ (affineChart param).opensRange = (affineChart (f param)).opensRange := by
  change ((eqToHom (congrArg projOf (map_curve f param).symm)) ≫ mapMap (curve param) f) ⁻¹ᵁ
    (chartZ (curve param)).opensRange = (chartZ (curve (f param))).opensRange
  rw [Scheme.Hom.comp_preimage, mapMap_preimage_chartZ,
    eqToHom_preimage_chartZ _ _ (map_curve f param).symm]

theorem isPullback_affineChart_mapFamily (f : R →+* S) (param : R) :
    IsPullback (Spec.map (affineMap f param)) (affineChart (f param))
      (affineChart param) (mapFamily f param) :=
  IsOpenImmersion.isPullback _ _ _ _ (affineChart_mapFamily f param)
    (mapFamily_preimage_affineChart f param)

/-- The x-coordinate on the affine chart. -/
abbrev affineX (param : R) : affineRing param :=
  AdjoinRoot.of (curve param).toAffine.polynomial Polynomial.X

/-- The y-coordinate on the affine chart. -/
abbrev affineY (param : R) : affineRing param :=
  AdjoinRoot.root (curve param).toAffine.polynomial

private theorem affineX_eq_coord (param : R) :
    affineX param = affineChartHom (curve param) (coordOf (curve param) 0) := by
  rw [affineChartHom, coordOf, coordLift_mk, MvPolynomial.eval₂_X]
  rfl

private theorem affineY_eq_coord (param : R) :
    affineY param = affineChartHom (curve param) (coordOf (curve param) 1) := by
  rw [affineChartHom, coordOf, coordLift_mk, MvPolynomial.eval₂_X]
  rfl

private theorem chartCoeffMap_coord (W : WeierstrassCurve R) (f : R →+* S)
    (W' : WeierstrassCurve S) (h : W.map f = W') (i : Fin 3) :
    chartCoeffMap W f W' h (affineChartHom W (coordOf W i)) =
      affineChartHom W' (coordOf W' i) := by
  subst W'
  have h := DFunLike.congr_fun (coordMap_affineChartHom W f) (coordOf W i)
  change affineChartHom (W.map f) (mapHom W f (coordOf W i)) =
    coordMap W f (affineChartHom W (coordOf W i)) at h
  rw [mapHom_coordOf] at h
  simpa only [chartCoeffMap, eqToHom_refl, Category.comp_id, CommRingCat.hom_ofHom] using h.symm

private theorem affineMap_coord (f : R →+* S) (param : R) (i : Fin 3) :
    affineMap f param (affineChartHom (curve param) (coordOf (curve param) i)) =
      affineChartHom (curve (f param)) (coordOf (curve (f param)) i) :=
  chartCoeffMap_coord _ f _ (map_curve f param) i

@[simp]
theorem affineMap_x (f : R →+* S) (param : R) :
    affineMap f param (affineX param) = affineX (f param) :=
  (congrArg (fun x => affineMap f param x) (affineX_eq_coord param)).trans
    ((affineMap_coord f param 0).trans (affineX_eq_coord (f param)).symm)

@[simp]
theorem affineMap_y (f : R →+* S) (param : R) :
    affineMap f param (affineY param) = affineY (f param) :=
  (congrArg (fun y => affineMap f param y) (affineY_eq_coord param)).trans
    ((affineMap_coord f param 1).trans (affineY_eq_coord (f param)).symm)

private theorem chartCoeffMap_constants (W : WeierstrassCurve R) (f : R →+* S)
    (W' : WeierstrassCurve S) (h : W.map f = W') (a : R) :
    chartCoeffMap W f W' h (algebraMap R W.toAffine.CoordinateRing a) =
      algebraMap S W'.toAffine.CoordinateRing (f a) := by
  subst W'
  have h := DFunLike.congr_fun (coordMap_affineChartHom W f) (algebraMap R (coordRingOf W) a)
  change affineChartHom (W.map f) (mapHom W f (algebraMap R _ a)) =
    coordMap W f (affineChartHom W (algebraMap R _ a)) at h
  rw [mapHom_algebraMap, affineChartHom_algebraMap, affineChartHom_algebraMap] at h
  simpa only [chartCoeffMap, eqToHom_refl, Category.comp_id, CommRingCat.hom_ofHom] using h.symm

@[simp]
theorem affineMap_constants (f : R →+* S) (param a : R) :
    affineMap f param (algebraMap R (curve param).toAffine.CoordinateRing a) =
      algebraMap S (curve (f param)).toAffine.CoordinateRing (f a) :=
  chartCoeffMap_constants _ f _ (map_curve f param) a

#print axioms chartZ_mapMap
#print axioms affineChart_mapFamily
#print axioms isPullback_affineChart_mapFamily

end HartshorneC.IncidenceLegendre
