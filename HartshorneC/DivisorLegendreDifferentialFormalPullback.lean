module

public import HartshorneC.DivisorLegendreDifferentialFormalMap
public import HartshorneC.OddFormalMorphism

/-! The series coefficient of the pulled-back normalized relative differential. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open HartshorneC.OddLegendre

namespace HartshorneC.DivisorLegendre

universe u

variable {R : Type u} [CommRing R]

local notation "E[" p "]" => projOf (IncidenceLegendre.curve p)
local notation "J[" p "]" => chartZ (IncidenceLegendre.curve p)
local notation "Ω[" p "]" => Scheme.Hom.relativeDifferentials (legendreMap p)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The pullback identity with the affine coordinates determines the
formal coefficient of the pulled differential. -/
theorem seriesCoefficient_pullback {param a param' a' : R}
    (s : FormalChart param a) (t : FormalChart param' a')
    (g : E[param] ⟶ E[param'])
    (G : FormalChart.AffineRing param' →ₐ[R] FormalChart.AffineRing param)
    (hg : J[param] ≫ g = Spec.map (CommRingCat.ofHom G.toRingHom) ≫ J[param'])
    (h : affineOpen param ≤ g ⁻¹ᵁ affineOpen param')
    {u : PowerSeries R} {hu : PowerSeries.HasSubst u}
    (hG : s.toPowerSeries.comp G = (PowerSeries.substAlgHom hu).comp t.toPowerSeries)
    (ω : Γ(Ω[param], affineOpen param))
    (hω : (g.appLE (affineOpen param') (affineOpen param) h (affineY param')) • ω =
      dSection param (g.appLE (affineOpen param') (affineOpen param) h (affineX param'))) :
    seriesCoefficient param (formalSeriesHom param s) (formalSeriesHom_constant param s) ω =
      (t.differential : PowerSeries R).subst u * PowerSeries.derivative u := by
  let ρ := formalSeriesHom param s
  let hρ := formalSeriesHom_constant param s
  let γ := g.appLE (affineOpen param') (affineOpen param) h
  have he := congrArg (seriesCoefficient param ρ hρ) hω
  change seriesCoefficient param ρ hρ (γ (affineY param') • ω) =
    seriesCoefficient param ρ hρ (dSection param (γ (affineX param'))) at he
  rw [seriesCoefficient_smul, seriesCoefficient_d] at he
  have hEval (z : Γ(E[param'], affineOpen param')) :
      ρ (γ z) = s.toPowerSeries (G ((chartRingIso J[param']).inv z)) :=
    formalSeriesHom_appLE s g (CommRingCat.ofHom G.toRingHom) hg h z
  have hy : ρ (γ (affineY param')) = s.toPowerSeries (G (FormalChart.affineY param')) := by
    rw [hEval]
    congr 2
    exact (chartRingIso J[param']).hom_inv_id_apply (FormalChart.affineY param')
  have hx : ρ (γ (affineX param')) = s.toPowerSeries (G (FormalChart.affineX param')) := by
    rw [hEval]
    congr 2
    exact (chartRingIso J[param']).hom_inv_id_apply (FormalChart.affineX param')
  obtain ⟨Y, hY, hseries⟩ := FormalChart.pullback_dx_div_y s t G hG
  rw [hy, hx, ← hY] at he
  calc
    seriesCoefficient param ρ hρ ω =
        (↑Y⁻¹ : PowerSeries R) * ((Y : PowerSeries R) * seriesCoefficient param ρ hρ ω) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑Y⁻¹ : PowerSeries R) * PowerSeries.derivative
        (s.toPowerSeries (G (FormalChart.affineX param'))) := by rw [he]
    _ = (t.differential : PowerSeries R).subst u * PowerSeries.derivative u := hseries

#print axioms seriesCoefficient_pullback

end HartshorneC.DivisorLegendre
