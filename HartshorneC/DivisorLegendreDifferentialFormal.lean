module

public import HartshorneC.DivisorLegendreDifferentialLocal
public import HartshorneC.OddFormalAffine
public import Mathlib.RingTheory.PowerSeries.Derivative
public import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Surjective

/-! Read relative differentials on the affine chart as formal power
series by applying the universal property of Kähler differentials. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open Stacks.AlgebraicGeometry.AffineDifferentials
open Stacks.AlgebraicGeometry.AffineDifferentialsIso
open HartshorneC.OddLegendre

namespace HartshorneC.DivisorLegendre

universe u

variable {R : Type u} [CommRing R] (param : R)

local notation "C" => IncidenceLegendre.curve param
local notation "E" => projOf C
local notation "f" => legendreMap param
local notation "Ω" => Scheme.Hom.relativeDifferentials f
local notation "U" => affineOpen param

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The projective immersion of the affine equation has affine image. -/
theorem affineOpen_isAffineOpen : IsAffineOpen U := by
  rw [affineOpen, Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange (chartZ C)

/-- The formal derivative after substituting an affine ring map is a derivation
relative to the base. -/
def seriesDerivation (ρ : Γ(E, U) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param U r) = PowerSeries.C r) :
    ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of (PowerSeries R) (PowerSeries R))).Derivation
      ((f).appLE ⊤ U le_top) :=
  ModuleCat.Derivation.mk
    (fun z => PowerSeries.derivative (ρ z))
    (by intro a b; rw [map_add, map_add])
    (by
      intro a b
      change PowerSeries.derivative (ρ (a * b)) =
        ρ a * PowerSeries.derivative (ρ b) + ρ b * PowerSeries.derivative (ρ a)
      rw [map_mul, Derivation.leibniz]
      rfl)
    (by
      intro a
      obtain ⟨r, rfl⟩ :=
        ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of R)).inv).mp inferInstance).2 a
      change PowerSeries.derivative (ρ (constantSection param U r)) = 0
      rw [hρ, PowerSeries.derivative_C])

/-- A ring-valued formal chart determines the coefficient of a section
of the cotangent sheaf in the formal parameter. -/
def derivativeInSeries (ρ : Γ(E, U) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param U r) = PowerSeries.C r) :
    (Ω).val.obj (.op U) ⟶
      (ModuleCat.restrictScalars ρ).obj (ModuleCat.of (PowerSeries R) (PowerSeries R)) := by
  let e := kaehlerToSections f ⊤ U le_top
  let : IsIso e :=
    isIso_kaehlerToSections f (affineOpen_isAffineOpen param) le_top (isAffineOpen_top _)
  exact inv e ≫ (seriesDerivation param ρ hρ).desc

/-- The formal power series coefficient read from a cotangent section. -/
abbrev seriesCoefficient (ρ : Γ(E, U) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param U r) = PowerSeries.C r) (s : Γ(Ω, U)) :
    PowerSeries R :=
  (derivativeInSeries param ρ hρ).hom s

theorem seriesCoefficient_d (ρ : Γ(E, U) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param U r) = PowerSeries.C r) (z : Γ(E, U)) :
    seriesCoefficient param ρ hρ (dSection param z) =
      PowerSeries.derivative (ρ z) := by
  let e := kaehlerToSections f ⊤ U le_top
  let : IsIso e :=
    isIso_kaehlerToSections f (affineOpen_isAffineOpen param) le_top (isAffineOpen_top _)
  have he : e.hom (CommRingCat.KaehlerDifferential.d z) = dSection param z :=
    kaehlerToSections_d f ⊤ U le_top z
  rw [← he]
  change ((e ≫ derivativeInSeries param ρ hρ).hom (CommRingCat.KaehlerDifferential.d z) :
    PowerSeries R) = _
  have hh : e ≫ derivativeInSeries param ρ hρ = (seriesDerivation param ρ hρ).desc := by
    change e ≫ inv e ≫ _ = _
    simp
  rw [hh]
  exact (seriesDerivation param ρ hρ).desc_d z

theorem seriesCoefficient_smul (ρ : Γ(E, U) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param U r) = PowerSeries.C r)
    (a : Γ(E, U)) (s : Γ(Ω, U)) :
    seriesCoefficient param ρ hρ (a • s) = ρ a * seriesCoefficient param ρ hρ s :=
  (derivativeInSeries param ρ hρ).hom.map_smul a s

/-- Map the affine functions of the curve to the given formal chart. -/
def formalSeriesHom {a : R} (c : FormalChart param a) : Γ(E, U) →+* PowerSeries R :=
  c.toPowerSeries.toRingHom.comp (chartRingIso (chartZ C)).inv.hom

theorem formalSeriesHom_constant {a : R} (c : FormalChart param a) (r : R) :
    formalSeriesHom param c (constantSection param U r) = PowerSeries.C r := by
  change (c.toPowerSeries.toRingHom.comp (chartRingIso (chartZ C)).inv.hom)
    (baseToSections f U r) = PowerSeries.C r
  have h := baseToSections_eq_chartRingIso _ _ (chartZ_projectionOf C)
  have h' : (baseToSections f U) r =
      (chartRingIso (chartZ C)).hom (algebraMap R (FormalChart.AffineRing param) r) :=
    congrArg (fun (t : CommRingCat.of R ⟶ Γ(E, U)) => t r) h
  rw [h']
  change c.toPowerSeries
    (((chartRingIso (chartZ C)).inv : _ ⟶ _) ((chartRingIso (chartZ C)).hom
      (algebraMap R (FormalChart.AffineRing param) r))) = _
  rw [Iso.hom_inv_id_apply]
  exact c.toPowerSeries.commutes r

@[simp] theorem formalSeriesHom_x {a : R} (c : FormalChart param a) :
    formalSeriesHom param c (affineX param) = c.x := by
  change c.toPowerSeries ((chartRingIso (chartZ C)).inv ((chartRingIso (chartZ C)).hom
    (FormalChart.affineX param))) = _
  rw [Iso.hom_inv_id_apply, FormalChart.toPowerSeries_affineX]

@[simp] theorem formalSeriesHom_y {a : R} (c : FormalChart param a) :
    formalSeriesHom param c (affineY param) = (c.y : PowerSeries R) := by
  change c.toPowerSeries ((chartRingIso (chartZ C)).inv ((chartRingIso (chartZ C)).hom
    (FormalChart.affineY param))) = _
  rw [Iso.hom_inv_id_apply, FormalChart.toPowerSeries_affineY]

/-- Restricting the normalized regular differential to a nonbranch formal
chart gives the coefficient y(t)⁻¹ of dt. -/
theorem seriesCoefficient_normalized {a : R} (c : FormalChart param a) {w : Γ(Ω, U)}
    (hw : affineY param • w = dSection param (affineX param)) :
    seriesCoefficient param (formalSeriesHom param c) (formalSeriesHom_constant param c) w =
      (c.differential : PowerSeries R) := by
  have he := congrArg (seriesCoefficient param (formalSeriesHom param c)
    (formalSeriesHom_constant param c)) hw
  rw [seriesCoefficient_smul, seriesCoefficient_d, formalSeriesHom_x, formalSeriesHom_y] at he
  have hc : PowerSeries.derivative c.x = 1 := by simp [FormalChart.x]
  rw [hc] at he
  exact (Units.inv_eq_of_mul_eq_one_right he).symm

#print axioms seriesCoefficient_d
#print axioms seriesCoefficient_normalized

end HartshorneC.DivisorLegendre
