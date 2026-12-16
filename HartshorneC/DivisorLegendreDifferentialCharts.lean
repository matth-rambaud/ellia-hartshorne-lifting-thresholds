module

public import HartshorneC.IncidenceLegendre
public import StacksFrontier.AlgebraicGeometry.AffineDifferentials.Basic

/-!
# Coordinates on the two open charts of the Legendre curve

We read the standard coordinate-ring presentations as the rings of
functions on the two affine opens. This makes the coordinates and their
restrictions available to the sheaf of relative differentials.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped Polynomial Polynomial.Bivariate
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorLegendre

universe u

variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false

/-- The algebra of sections on the image of an affine open immersion, as
read in its affine presentation. -/
def chartRingIso {A : Type u} [CommRing A] {X : Scheme.{u}}
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] :
    CommRingCat.of A ≅ Γ(X, j ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso (.of A)).symm ≪≫ (j.appIso ⊤).symm

/-- The map on sections from the base to the affine open. -/
def baseToSections {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) (U : X.Opens) :
    CommRingCat.of R ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ p.appLE ⊤ U (by simpa only [p.preimage_top] using le_top)

theorem baseToSections_eq_chartRingIso {A : Type u} [CommRing A] [Algebra R A]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    baseToSections p (j ''ᵁ ⊤) = CommRingCat.ofHom (algebraMap R A) ≫
      (chartRingIso j).hom := by
  apply (cancel_mono (j.appIso ⊤).hom).mp
  simp only [chartRingIso, baseToSections, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  change (Scheme.ΓSpecIso (.of R)).inv ≫ (j ≫ p).appTop =
    CommRingCat.ofHom (algebraMap R A) ≫ (Scheme.ΓSpecIso (.of A)).inv
  rw [hj]
  exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))).symm

section Legendre

variable (param : R)

local notation "C" => IncidenceLegendre.curve param

/-- The structure map of the Legendre plane cubic. -/
abbrev legendreMap := projectionOf C

/-- The open where the original affine equation is defined. -/
def affineOpen : (projOf C).Opens := chartZ C ''ᵁ ⊤

/-- The open where the middle homogeneous coordinate is invertible. -/
def infinityOpen : (projOf C).Opens := chartY C ''ᵁ ⊤

/-- The two projective charts cover the curve. -/
theorem affineOpen_sup_infinityOpen : affineOpen param ⊔ infinityOpen param = ⊤ := by
  rw [affineOpen, infinityOpen, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange, opensRange_chartZ, opensRange_chartY,
    basicOpenOf_two_sup_basicOpenOf_one]

def affineX : Γ(projOf C, affineOpen param) :=
  (chartRingIso (chartZ C)).hom.hom (AdjoinRoot.of _ Polynomial.X)

def affineY : Γ(projOf C, affineOpen param) :=
  (chartRingIso (chartZ C)).hom.hom (AdjoinRoot.root _)

def infinityX : Γ(projOf C, infinityOpen param) :=
  (chartRingIso (chartY C)).hom.hom (chartYX C)

def infinityZ : Γ(projOf C, infinityOpen param) :=
  (chartRingIso (chartY C)).hom.hom (chartYZ C)

/-- The affine equation, written in the sections on the open chart. -/
theorem affine_equation :
    affineY param ^ 2 - (affineX param ^ 3 -
      (1 + baseToSections (legendreMap param) (affineOpen param) param) * affineX param ^ 2 +
      baseToSections (legendreMap param) (affineOpen param) param * affineX param) = 0 := by
  let e : (IncidenceLegendre.curve param).toAffine.CoordinateRing →+*
      Γ(projOf C, affineOpen param) := (chartRingIso (chartZ C)).hom.hom
  have hc : baseToSections (legendreMap param) (affineOpen param) param =
      e (algebraMap R (IncidenceLegendre.curve param).toAffine.CoordinateRing param) := by
    exact congrArg (fun (f : CommRingCat.of R ⟶ Γ(projOf C, affineOpen param)) => f param)
      (baseToSections_eq_chartRingIso _ _ (chartZ_projectionOf C))
  let f := (IncidenceLegendre.curve param).toAffine.polynomial
  have eq : Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f)
      (Y ^ 2 - Polynomial.C (OddLegendre.cubic param)) = 0 := by
    rw [← IncidenceLegendre.affine_polynomial]
    exact AdjoinRoot.eval₂_root f
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_one, Polynomial.eval₂_mul, OddLegendre.cubic, map_sub, map_mul, map_one] at eq
  have he := congrArg e eq
  simp only [map_sub, map_pow, map_mul, map_one, map_zero] at he
  change e (AdjoinRoot.root f) ^ 2 -
      (e (AdjoinRoot.of f Polynomial.X) ^ 3 -
        (1 + baseToSections (legendreMap param) (affineOpen param) param) *
          e (AdjoinRoot.of f Polynomial.X) ^ 2 +
        baseToSections (legendreMap param) (affineOpen param) param *
          e (AdjoinRoot.of f Polynomial.X)) = 0
  have hc' : e (algebraMap R (IncidenceLegendre.curve param).toAffine.CoordinateRing param) =
      e (AdjoinRoot.of f (Polynomial.C param)) := rfl
  rw [hc, hc']
  linear_combination he

/-- The equation on the chart containing infinity, written in sections. -/
theorem infinity_equation :
    infinityZ param - (infinityX param ^ 3 -
      (1 + baseToSections (legendreMap param) (infinityOpen param) param) *
        infinityX param ^ 2 * infinityZ param +
      baseToSections (legendreMap param) (infinityOpen param) param *
        infinityX param * infinityZ param ^ 2) = 0 := by
  let e : ChartYRing C →+* Γ(projOf C, infinityOpen param) := (chartRingIso (chartY C)).hom.hom
  have hc : baseToSections (legendreMap param) (infinityOpen param) param =
      e (algebraMap R (ChartYRing C) param) := by
    exact congrArg (fun (f : CommRingCat.of R ⟶ Γ(projOf C, infinityOpen param)) => f param)
      (baseToSections_eq_chartRingIso _ _ (chartY_projectionOf C))
  have eq := chartY_equation C
  have eq' : chartYZ C - (chartYX C ^ 3 -
      (1 + algebraMap R (ChartYRing C) param) * chartYX C ^ 2 * chartYZ C +
      algebraMap R (ChartYRing C) param * chartYX C * chartYZ C ^ 2) = 0 := by
    change chartYZ C + algebraMap R (ChartYRing C) (0 : R) * chartYX C * chartYZ C +
        algebraMap R (ChartYRing C) (0 : R) * chartYZ C ^ 2 -
      (chartYX C ^ 3 + algebraMap R (ChartYRing C) (-(1 + param)) * chartYX C ^ 2 *
        chartYZ C + algebraMap R (ChartYRing C) param * chartYX C * chartYZ C ^ 2 +
        algebraMap R (ChartYRing C) (0 : R) * chartYZ C ^ 3) = 0 at eq
    simp only [map_zero, zero_mul, add_zero, map_neg, map_add, map_one] at eq
    linear_combination eq
  have he := congrArg e eq'
  simp only [map_sub, map_pow, map_add, map_mul, map_one, map_zero] at he
  change e (chartYZ C) - (e (chartYX C) ^ 3 -
      (1 + baseToSections (legendreMap param) (infinityOpen param) param) *
        e (chartYX C) ^ 2 * e (chartYZ C) +
      baseToSections (legendreMap param) (infinityOpen param) param *
        e (chartYX C) * e (chartYZ C) ^ 2) = 0
  rw [hc]
  exact he

end Legendre

#print axioms affine_equation
#print axioms infinity_equation

end HartshorneC.DivisorLegendre
