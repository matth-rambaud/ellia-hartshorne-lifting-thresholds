module

public import HartshorneC.DivisorLegendreDifferentialFormalReduction
public import HartshorneC.OddLegendreDivided

/-! The formal Frobenius obstruction in the relative differential sheaf. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open HartshorneC.OddLegendre

namespace HartshorneC.DivisorLegendre

universe u

variable {R k : Type u} [CommRing R] [Field k]

local notation "E[" p "]" => projOf (IncidenceLegendre.curve p)
local notation "Ω[" p "]" => Scheme.Hom.relativeDifferentials (legendreMap p)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A divided affine pullback with the formal Frobenius coefficient cannot
reduce to the restriction of a global differential on the special fibre. -/
theorem false_of_dividedAffineForm (red : R →+* k) (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2)
    [CharP k p] (hr : ExactPrimeReduction red p) {param a : k} {paramW aW : R}
    (hΔ : IsUnit (IncidenceLegendre.curve param).Δ)
    (hparam : (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (c : FormalChart param a) (s : FormalChart paramW aW)
    (α : Γ(E[paramW], affineOpen paramW) →+* Γ(E[param], affineOpen param))
    (β : Γ(Ω[paramW], affineOpen paramW) →+ Γ(Ω[param], affineOpen param))
    (hβsmul : ∀ (a : Γ(E[paramW], affineOpen paramW)) (s : Γ(Ω[paramW], affineOpen paramW)),
      β (a • s) = α a • β s)
    (hβd : ∀ z, β (dSection paramW z) = dSection param (α z))
    (hcomm : ∀ z, (formalSeriesHom paramW s z).map red = formalSeriesHom param c (α z))
    (g u : PowerSeries R) (hu : u.map red = PowerSeries.X ^ p)
    (hg : red g.constantCoeff ≠ 0)
    (ω w : Γ(Ω[paramW], affineOpen paramW)) (η : Γ(Ω[param], ⊤))
    (hω : seriesCoefficient paramW (formalSeriesHom paramW s) (formalSeriesHom_constant paramW s) ω =
      g.subst u * PowerSeries.derivative u)
    (hw : p • w = ω) (hη : β w = resDifferential param (le_top : affineOpen param ≤ ⊤) η) :
    False := by
  let ρ := formalSeriesHom paramW s
  let hρ := formalSeriesHom_constant paramW s
  let D := seriesCoefficient paramW ρ hρ w
  have hD : PowerSeries.C (p : R) * D = g.subst u * PowerSeries.derivative u := by
    rw [← hω]
    exact (seriesCoefficient_nsmul paramW ρ hρ p w).symm.trans
      (congrArg (seriesCoefficient paramW ρ hρ) hw)
  have he := seriesCoefficient_reduction red α β hβsmul hβd ρ hρ
    (formalSeriesHom param c) (formalSeriesHom_constant param c) hcomm w
  change D.map red = _ at he
  rw [hη] at he
  obtain ⟨b, hb⟩ := exists_global_seriesCoefficient_scalar param hΔ c η
  rw [hb, FormalChart.differential_eq_inv] at he
  exact divided_pullback_ne_legendre red p hp hp₂ hr g u D hu hg hD param a hparam
    (c.y : PowerSeries k) (c.y.isUnit.map PowerSeries.constantCoeff).ne_zero
    (c.square_eq.trans (translatedCubic_eq param a)) b he

#print axioms false_of_dividedAffineForm

end HartshorneC.DivisorLegendre
