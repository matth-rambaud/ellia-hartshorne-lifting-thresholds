module

public import HartshorneC.DivisorLegendreDifferentialFormal
public import HartshorneC.DivisorLegendreDifferentialGlobal
public import HartshorneC.DivisorLegendreDifferentialDimension

/-! Compatibility of the formal coefficient with reduction, and the
coefficient description for all global differentials on the special fibre. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open Stacks.AlgebraicGeometry.AffineDifferentials
open Stacks.AlgebraicGeometry.AffineDifferentialsIso
open HartshorneC.OddLegendre

namespace HartshorneC.DivisorLegendre

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

local notation "E[" p "]" => projOf (IncidenceLegendre.curve p)
local notation "Ω[" p "]" => Scheme.Hom.relativeDifferentials (legendreMap p)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem seriesCoefficient_add (param : R) (ρ : Γ(E[param], affineOpen param) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param (affineOpen param) r) = PowerSeries.C r)
    (s t : Γ(Ω[param], affineOpen param)) :
    seriesCoefficient param ρ hρ (s + t) = seriesCoefficient param ρ hρ s +
      seriesCoefficient param ρ hρ t :=
  (derivativeInSeries param ρ hρ).hom.map_add s t

@[simp] theorem seriesCoefficient_zero (param : R) (ρ : Γ(E[param], affineOpen param) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param (affineOpen param) r) = PowerSeries.C r) :
    seriesCoefficient param ρ hρ 0 = 0 :=
  (derivativeInSeries param ρ hρ).hom.map_zero

theorem span_dSection (param : R) :
    Submodule.span Γ(E[param], affineOpen param) (Set.range (dSection param (U := affineOpen param))) = ⊤ := by
  let f := legendreMap param
  let c := kaehlerToSections f ⊤ (affineOpen param) le_top
  let : IsIso c :=
    isIso_kaehlerToSections f (affineOpen_isAffineOpen param) le_top (isAffineOpen_top _)
  let e := (asIso c).toLinearEquiv
  let : Algebra Γ(Spec (.of R), ⊤) Γ(E[param], affineOpen param) :=
    (f.appLE ⊤ (affineOpen param) le_top).hom.toAlgebra
  have he (a : Γ(E[param], affineOpen param)) :
      e (KaehlerDifferential.D Γ(Spec (.of R), ⊤) Γ(E[param], affineOpen param) a) = dSection param a :=
    kaehlerToSections_d f ⊤ (affineOpen param) le_top a
  change Submodule.span Γ(E[param], affineOpen param) (Set.range fun a => dSection param a) = _
  simp only [← he]
  change Submodule.span _ (Set.range
    (e.toLinearMap ∘ KaehlerDifferential.D Γ(Spec (.of R), ⊤) Γ(E[param], affineOpen param))) = _
  rw [Set.range_comp, ← Submodule.map_span, KaehlerDifferential.span_range_derivation,
    Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

private theorem derivative_map (red : R →+* S) (s : PowerSeries R) :
    (PowerSeries.derivative s).map red = PowerSeries.derivative (s.map red) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add,
    map_natCast, map_one]

/-- Formal evaluation commutes with coefficientwise reduction whenever
the maps of affine functions and affine differential sections are
compatible with the formal charts. -/
theorem seriesCoefficient_reduction {param : R} {param₀ : S} (red : R →+* S)
    (α : Γ(E[param], affineOpen param) →+* Γ(E[param₀], affineOpen param₀))
    (β : Γ(Ω[param], affineOpen param) →+ Γ(Ω[param₀], affineOpen param₀))
    (hβsmul : ∀ (a : Γ(E[param], affineOpen param)) (s : Γ(Ω[param], affineOpen param)),
      β (a • s) = α a • β s)
    (hβd : ∀ a, β (dSection param a) = dSection param₀ (α a))
    (ρ : Γ(E[param], affineOpen param) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param (affineOpen param) r) = PowerSeries.C r)
    (ρ₀ : Γ(E[param₀], affineOpen param₀) →+* PowerSeries S)
    (hρ₀ : ∀ r : S, ρ₀ (constantSection param₀ (affineOpen param₀) r) = PowerSeries.C r)
    (hcomm : ∀ a, (ρ a).map red = ρ₀ (α a)) (s : Γ(Ω[param], affineOpen param)) :
    (seriesCoefficient param ρ hρ s).map red = seriesCoefficient param₀ ρ₀ hρ₀ (β s) := by
  have hs : s ∈ Submodule.span Γ(E[param], affineOpen param) (Set.range (dSection param (U := affineOpen param))) :=
    (span_dSection param).ge Submodule.mem_top
  induction hs using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [seriesCoefficient_d, hβd, seriesCoefficient_d, derivative_map, hcomm]
  | zero => rw [map_zero, seriesCoefficient_zero, map_zero, seriesCoefficient_zero]
  | add x y _ _ hx hy => rw [map_add, seriesCoefficient_add, map_add, seriesCoefficient_add, hx, hy]
  | smul a x _ hx => rw [hβsmul, seriesCoefficient_smul, seriesCoefficient_smul, map_mul, hcomm, hx]

/-- Restricting the global Legendre differential to the affine chart
and then to a nonbranch formal chart gives y(t)⁻¹. -/
theorem globalForm_seriesCoefficient (param : R) (hΔ : IsUnit (IncidenceLegendre.curve param).Δ)
    {a : R} (c : FormalChart param a) :
    seriesCoefficient param (formalSeriesHom param c) (formalSeriesHom_constant param c)
        (resDifferential param (le_top : affineOpen param ≤ ⊤) (globalForm param hΔ)) =
      (c.differential : PowerSeries R) :=
  seriesCoefficient_normalized param c (globalForm_affine param hΔ)

/-- The existence of a nonbranch formal chart detects that the global
Legendre differential is nonzero. -/
theorem globalForm_ne_zero [Nontrivial R] (param : R) (hΔ : IsUnit (IncidenceLegendre.curve param).Δ)
    {a : R} (c : FormalChart param a) : globalForm param hΔ ≠ 0 := by
  intro h
  have he := globalForm_seriesCoefficient param hΔ c
  rw [h, map_zero, seriesCoefficient_zero] at he
  exact c.differential.ne_zero he.symm

/-- The formal coefficient of any global differential over a field is
a constant times the inverse second coordinate of the nonbranch chart. -/
theorem exists_global_seriesCoefficient_scalar {k : Type u} [Field k] (param : k)
    (hΔ : IsUnit (IncidenceLegendre.curve param).Δ) {a : k} (c : FormalChart param a)
    (η : Γ(Ω[param], ⊤)) : ∃ b : k,
    seriesCoefficient param (formalSeriesHom param c) (formalSeriesHom_constant param c)
        (resDifferential param (le_top : affineOpen param ≤ ⊤) η) =
      PowerSeries.C b * (c.differential : PowerSeries k) := by
  obtain ⟨b, hb⟩ := exists_smul_differential param hΔ (globalForm_ne_zero param hΔ c) η
  refine ⟨b, ?_⟩
  let f := legendreMap param
  have hc : resFunction (le_top : affineOpen param ≤ ⊤)
      (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom b) =
      constantSection param (affineOpen param) b := by
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) ≫
      (E[param]).presheaf.map (homOfLE le_top).op).hom b = _
    rw [Category.assoc]
    rfl
  rw [← hb, resDifferential_smul, seriesCoefficient_smul, hc, formalSeriesHom_constant,
    globalForm_seriesCoefficient]

/-- Multiplication by a natural-number scalar becomes multiplication
by its constant power series. -/
theorem seriesCoefficient_nsmul (param : R) (ρ : Γ(E[param], affineOpen param) →+* PowerSeries R)
    (hρ : ∀ r : R, ρ (constantSection param (affineOpen param) r) = PowerSeries.C r)
    (n : ℕ) (s : Γ(Ω[param], affineOpen param)) :
    seriesCoefficient param ρ hρ (n • s) = PowerSeries.C (n : R) *
      seriesCoefficient param ρ hρ s := by
  change ((derivativeInSeries param ρ hρ).hom (n • s) : PowerSeries R) = _
  rw [map_nsmul]
  change n • (seriesCoefficient param ρ hρ s) = _
  rw [nsmul_eq_mul, map_natCast]

#print axioms seriesCoefficient_reduction
#print axioms globalForm_seriesCoefficient
#print axioms globalForm_ne_zero
#print axioms exists_global_seriesCoefficient_scalar

end HartshorneC.DivisorLegendre
