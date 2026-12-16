module

public import HartshorneC.IncidenceLegendreChart

/-! Change of coefficients on the projective infinity chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HartshorneC.IncidenceLegendre
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped Polynomial Polynomial.Bivariate

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R S : Type u} [CommRing R] [CommRing S]

private theorem chartYPolynomial_map (W : WeierstrassCurve R) (f : R →+* S) :
    (chartYPolynomial W).map (Polynomial.mapRingHom f) = chartYPolynomial (W.map f) := by
  simp [chartYPolynomial, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]

/-- Coefficient change on the affine ring of the infinity chart. -/
def chartYMapHom (W : WeierstrassCurve R) (f : R →+* S) : ChartYRing W →+* ChartYRing (W.map f) :=
  AdjoinRoot.map (Polynomial.mapRingHom f) _ _ (by rw [chartYPolynomial_map])

@[simp]
theorem chartYMapHom_x (W : WeierstrassCurve R) (f : R →+* S) :
    chartYMapHom W f (chartYX W) = chartYX (W.map f) := by
  simp [chartYMapHom, chartYX]

@[simp]
theorem chartYMapHom_z (W : WeierstrassCurve R) (f : R →+* S) :
    chartYMapHom W f (chartYZ W) = chartYZ (W.map f) := by
  simp [chartYMapHom, chartYZ]

@[simp]
theorem chartYMapHom_constant (W : WeierstrassCurve R) (f : R →+* S) (a : R) :
    chartYMapHom W f (algebraMap R (ChartYRing W) a) = algebraMap S (ChartYRing (W.map f)) (f a) := by
  simp [algebraMap_chartYRing, chartYMapHom]

private theorem mapHom_coordOf (W : WeierstrassCurve R) (f : R →+* S) (a : Fin 3) :
    (mapHom W f : coordRingOf W →+* coordRingOf (W.map f)) (coordOf W a) = coordOf (W.map f) a := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.X a)) = _
  rw [MvPolynomial.map_X]

private theorem mapHom_constant (W : WeierstrassCurve R) (f : R →+* S) (a : R) :
    (mapHom W f : coordRingOf W →+* coordRingOf (W.map f)) (algebraMap R (coordRingOf W) a) =
      algebraMap S (coordRingOf (W.map f)) (f a) := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.C a)) = _
  rw [MvPolynomial.map_C]
  rfl

private theorem chartYHom_constant (W : WeierstrassCurve R) (a : R) :
    chartYHom W (algebraMap R (coordRingOf W) a) = algebraMap R (ChartYRing W) a := by
  rw [algebraMap_coordRingOf, chartYHom, coordLift_mk, MvPolynomial.eval₂_C, algebraMap_chartYRing]

private theorem chartYHom_x (W : WeierstrassCurve R) :
    chartYHom W (coordOf W 0) = chartYX W := by
  simp [chartYHom, coordLift_mk]

private theorem chartYMapHom_comp_chartYHom (W : WeierstrassCurve R) (f : R →+* S) :
    (chartYMapHom W f).comp (chartYHom W) =
      (chartYHom (W.map f)).comp (mapHom W f : coordRingOf W →+* coordRingOf (W.map f)) := by
  refine coordRingOf_ringHom_ext W (fun a => ?_) (fun n => ?_)
  · change chartYMapHom W f (chartYHom W (algebraMap R _ a)) =
      chartYHom (W.map f) ((mapHom W f : coordRingOf W →+* _) (algebraMap R _ a))
    rw [chartYHom_constant, mapHom_constant, chartYHom_constant, chartYMapHom_constant]
  · change chartYMapHom W f (chartYHom W (coordOf W n)) =
      chartYHom (W.map f) ((mapHom W f : coordRingOf W →+* _) (coordOf W n))
    rw [mapHom_coordOf]
    fin_cases n
    · change chartYMapHom W f (chartYHom W (coordOf W 0)) = chartYHom (W.map f) (coordOf (W.map f) 0)
      rw [chartYHom_x, chartYHom_x, chartYMapHom_x]
    · change chartYMapHom W f (chartYHom W (coordOf W 1)) = chartYHom (W.map f) (coordOf (W.map f) 1)
      rw [chartYHom_coordOf_one, chartYHom_coordOf_one, map_one]
    · change chartYMapHom W f (chartYHom W (coordOf W 2)) = chartYHom (W.map f) (coordOf (W.map f) 2)
      rw [chartYHom_coordOf_two, chartYHom_coordOf_two, chartYMapHom_z]

private theorem specPoint_mapMap (W : WeierstrassCurve R) (f : R →+* S)
    {T : Type u} [CommRing T] (κ : coordRingOf (W.map f) →+* T) (hκ) (hκf) :
    specPoint (W.map f) κ hκ ≫ mapMap W f =
      specPoint W (κ.comp (mapHom W f : coordRingOf W →+* coordRingOf (W.map f))) hκf := by
  unfold specPoint
  exact fromOfGlobalSections_comp_mapMap (C := W) f _ _ _

/-- Coefficient change on the coordinate ring induces the restriction of the projective
coefficient map to the infinity chart. -/
theorem chartY_mapMap (W : WeierstrassCurve R) (f : R →+* S) :
    chartY (W.map f) ≫ mapMap W f =
      Spec.map (CommRingCat.ofHom (chartYMapHom W f)) ≫ chartY W := by
  have hL : (HomogeneousIdeal.irrelevant (gradingOf W)).toIdeal.map
      ((chartYMapHom W f).comp (chartYHom W)) = ⊤ :=
    map_irrelevant_eq_top_of_isUnit W _ 1 (by simp [chartYHom_coordOf_one])
  have hR : (HomogeneousIdeal.irrelevant (gradingOf W)).toIdeal.map
      ((chartYHom (W.map f)).comp (mapHom W f)) = ⊤ := by
    rwa [chartYMapHom_comp_chartYHom] at hL
  unfold chartY
  rw [specPoint_mapMap W f _ _ hR, SpecMap_specPoint _ _ _ _ hL]
  exact specPoint_congr W (chartYMapHom_comp_chartYHom W f).symm hR hL

/-- The infinity chart ring of a Legendre curve. -/
abbrev infinityRing (param : R) : CommRingCat.{u} := CommRingCat.of (ChartYRing (curve param))

/-- The projective infinity chart of a Legendre curve. -/
abbrev infinityChart (param : R) : Spec (infinityRing param) ⟶ (family param).total := chartY _

/-- Coefficient change on the infinity chart with an explicit target equation. -/
def chartYMapTransport (W : WeierstrassCurve R) (f : R →+* S)
    (W' : WeierstrassCurve S) (h : W.map f = W') :
    CommRingCat.of (ChartYRing W) ⟶ CommRingCat.of (ChartYRing W') :=
  CommRingCat.ofHom (chartYMapHom W f) ≫
    eqToHom (congrArg (fun V : WeierstrassCurve S => CommRingCat.of (ChartYRing V)) h)

private theorem chartYMapTransport_x (W : WeierstrassCurve R) (f : R →+* S)
    (W' : WeierstrassCurve S) (h : W.map f = W') :
    chartYMapTransport W f W' h (chartYX W) = chartYX W' := by
  subst W'
  unfold chartYMapTransport
  simp only [eqToHom_refl, Category.comp_id]
  change chartYMapHom W f (chartYX W) = _
  exact chartYMapHom_x W f

private theorem chartYMapTransport_z (W : WeierstrassCurve R) (f : R →+* S)
    (W' : WeierstrassCurve S) (h : W.map f = W') :
    chartYMapTransport W f W' h (chartYZ W) = chartYZ W' := by
  subst W'
  unfold chartYMapTransport
  simp only [eqToHom_refl, Category.comp_id]
  change chartYMapHom W f (chartYZ W) = _
  exact chartYMapHom_z W f

private theorem chartYMapTransport_constant (W : WeierstrassCurve R) (f : R →+* S)
    (W' : WeierstrassCurve S) (h : W.map f = W') (a : R) :
    chartYMapTransport W f W' h (algebraMap R (ChartYRing W) a) =
      algebraMap S (ChartYRing W') (f a) := by
  subst W'
  unfold chartYMapTransport
  simp only [eqToHom_refl, Category.comp_id]
  change chartYMapHom W f (algebraMap R (ChartYRing W) a) = _
  exact chartYMapHom_constant W f a

/-- The map of infinity chart rings induced by changing the Legendre parameter. -/
def infinityMap (f : R →+* S) (param : R) : infinityRing param ⟶ infinityRing (f param) :=
  chartYMapTransport (curve param) f (curve (f param)) (map_curve f param)

@[simp]
theorem infinityMap_x (f : R →+* S) (param : R) :
    infinityMap f param (chartYX (curve param)) = chartYX (curve (f param)) :=
  chartYMapTransport_x (curve param) f (curve (f param)) (map_curve f param)

@[simp]
theorem infinityMap_z (f : R →+* S) (param : R) :
    infinityMap f param (chartYZ (curve param)) = chartYZ (curve (f param)) :=
  chartYMapTransport_z (curve param) f (curve (f param)) (map_curve f param)

@[simp]
theorem infinityMap_constant (f : R →+* S) (param a : R) :
    infinityMap f param (algebraMap R (ChartYRing (curve param)) a) =
      algebraMap S (ChartYRing (curve (f param))) (f a) :=
  chartYMapTransport_constant (curve param) f (curve (f param)) (map_curve f param) a

private theorem chartY_eqToHom (W W' : WeierstrassCurve S) (h : W = W') :
    chartY W' ≫ eqToHom (congrArg projOf h.symm) =
      Spec.map (eqToHom (congrArg (fun W : WeierstrassCurve S => CommRingCat.of (ChartYRing W)) h)) ≫
        chartY W := by
  subst W'
  simp

@[reassoc]
theorem infinityChart_mapFamily (f : R →+* S) (param : R) :
    infinityChart (f param) ≫ mapFamily f param = Spec.map (infinityMap f param) ≫ infinityChart param := by
  change chartY (curve (f param)) ≫
      (eqToHom (congrArg projOf (map_curve f param).symm) ≫ mapMap (curve param) f) =
    Spec.map (infinityMap f param) ≫ chartY (curve param)
  rw [← Category.assoc, chartY_eqToHom _ _ (map_curve f param), Category.assoc,
    chartY_mapMap, ← Spec.map_comp_assoc]
  rfl

private theorem mapMap_preimage_chartY (W : WeierstrassCurve R) (f : R →+* S) :
    mapMap W f ⁻¹ᵁ (chartY W).opensRange = (chartY (W.map f)).opensRange := by
  rw [opensRange_chartY, opensRange_chartY]
  change (Proj.map (mapHom W f) (irrelevant_le_map_mapHom W f)) ⁻¹ᵁ
    (Proj.basicOpen (gradingOf W) (coordOf W 1)) =
      Proj.basicOpen (gradingOf (W.map f)) (coordOf (W.map f) 1)
  rw [Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen (gradingOf (W.map f))) (mapHom_coordOf W f 1)

private theorem eqToHom_preimage_chartY (W W' : WeierstrassCurve S) (h : W = W') :
    (eqToHom (congrArg projOf h)) ⁻¹ᵁ (chartY W').opensRange = (chartY W).opensRange := by
  subst W'
  simp

theorem mapFamily_preimage_infinityChart (f : R →+* S) (param : R) :
    mapFamily f param ⁻¹ᵁ (infinityChart param).opensRange = (infinityChart (f param)).opensRange := by
  change ((eqToHom (congrArg projOf (map_curve f param).symm)) ≫ mapMap (curve param) f) ⁻¹ᵁ
    (chartY (curve param)).opensRange = (chartY (curve (f param))).opensRange
  rw [Scheme.Hom.comp_preimage, mapMap_preimage_chartY,
    eqToHom_preimage_chartY _ _ (map_curve f param).symm]

theorem isPullback_infinityChart_mapFamily (f : R →+* S) (param : R) :
    IsPullback (Spec.map (infinityMap f param)) (infinityChart (f param))
      (infinityChart param) (mapFamily f param) :=
  IsOpenImmersion.isPullback _ _ _ _ (infinityChart_mapFamily f param)
    (mapFamily_preimage_infinityChart f param)

#print axioms isPullback_infinityChart_mapFamily

end HartshorneC.IncidenceGraphChart
