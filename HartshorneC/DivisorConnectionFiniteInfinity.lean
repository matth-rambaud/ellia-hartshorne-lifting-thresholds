module

public import HartshorneC.DivisorConnectionMixedChartOpens
public import HartshorneC.DivisorConnectionFiniteLegendre
public import HartshorneC.DivisorConnectionInfinityLocalForms
public import HartshorneC.DivisorConnectionProductCoordinates
public import HartshorneC.DivisorConnectionRationalCoordinates

/-! The connection form on the finite-source, infinity-target product chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphChart HartshorneC.IncidenceGraphTwist
open HartshorneC.IncidenceGraphFrame HartshorneC.OddGraph
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped Polynomial KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 50000

variable (p : ℕ) {k : Type u} [Field k] [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "X₀" => product param q
local notation "f₀" => productProjection param q
local notation "π₁" => pullback.fst (family param).map (family q).map
local notation "π₂" => pullback.snd (family param).map (family q).map
local notation "IΓ" => (relativeFrobeniusGraph p k param).ker
local notation "IB" => boundary param q
local notation "K" => (X₀).functionField
local notation "Ω₀" => relativeDifferentials f₀
local notation "U" => (finiteProductOpen p param).val
local notation "W₀" => (finiteInfinityProductOpen p param).val
local notation "W" => (finiteInfinityConnectionOpen p param).val
local notation "r₂" => targetInfinityPullRight param q (affineChart param) (affineChart_projection param)

private theorem hleft₀ : W₀ ≤ π₁ ⁻¹ᵁ DivisorLegendre.affineOpen param :=
  productSpecOpen_le_fst_preimage _ _ _ _ (affineChart_projection param) (chartY_projectionOf (curve q))

private theorem hright₀ : W₀ ≤ π₂ ⁻¹ᵁ DivisorLegendre.infinityOpen q :=
  productSpecOpen_le_snd_preimage _ _ _ _ (affineChart_projection param) (chartY_projectionOf (curve q))

private theorem hleftFinite : U ≤ π₁ ⁻¹ᵁ DivisorLegendre.affineOpen param :=
  productSpecOpen_le_fst_preimage _ _ _ _ (affineChart_projection param) (affineChart_projection q)

private abbrev hW : W ≤ W₀ := (X₀).basicOpen_le (finiteInfinityConnectionTest p param)
private abbrev hleft : W ≤ π₁ ⁻¹ᵁ DivisorLegendre.affineOpen param := (hW p param).trans (hleft₀ p param)
private abbrev hright : W ≤ π₂ ⁻¹ᵁ DivisorLegendre.infinityOpen q := (hW p param).trans (hright₀ p param)

private lemma mixed_leftX_restrict :
    restrictFunction (hW p param) (finiteInfinityLeftX p param) =
      (π₁).appLE _ W (hleft p param) (DivisorLegendre.affineX param) :=
  ConcreteCategory.congr_hom ((π₁).appLE_map (hleft₀ p param) (homOfLE (hW p param)).op)
    (DivisorLegendre.affineX param)

private lemma mixed_pullRight_restrict (a : Γ((family q).total, DivisorLegendre.infinityOpen q)) :
    restrictFunction (hW p param) (r₂ a) = (π₂).appLE _ W (hright p param) a :=
  ConcreteCategory.congr_hom ((π₂).appLE_map (hright₀ p param) (homOfLE (hW p param)).op) a

private theorem mixed_chart_constant [IsIntegral (X₀)] (a : k) :
    letI := chartAlgebra f₀ W
    (π₂).appLE _ W (hright p param) (DivisorLegendre.constantSection q (DivisorLegendre.infinityOpen q) a) =
      algebraMap k Γ(X₀, W) a := by
  let := chartAlgebra f₀ W
  change (DivisorLegendre.baseToSections (family q).map (DivisorLegendre.infinityOpen q) ≫
    (π₂).appLE _ W (hright p param)).hom a = _
  rw [DivisorLegendre.baseToSections, Category.assoc, Scheme.Hom.appLE_comp_appLE, ← productProjection_eq_snd]
  rfl

/-- The selected finite-infinity chart has the actual connection form, for
the fixed corrected rational form computed on the finite product chart. -/
theorem finiteInfinityProduct_exists_local_connection_form [IsAlgClosed k] [IsIntegral (X₀)]
    [IsSeparated (family q).map] (hΔ : IsUnit (curve q).Δ) (h2 : (2 : k) ≠ 0)
    (hne : Nonempty U) (hneW : Nonempty W) :
    letI := genericSpecAlgebra f₀
    ∃ (l : LocalEquation IΓ (finiteInfinityConnectionOpen p param))
      (l' : LocalEquation IB (finiteInfinityConnectionOpen p param)) (beta : (Ω₀).val.obj (op W)),
      genericForm f₀ W hneW beta = finiteProductRationalForm p param hΔ hne -
        rationalDlog (KaehlerDifferential.D k K)
          (equationInFunctionField l hneW / equationInFunctionField l' hneW) := by
  let := genericSpecAlgebra f₀
  let := chartAlgebra f₀ W
  let x := (π₁).appLE _ W (hleft p param) (DivisorLegendre.affineX param)
  let y := (π₁).appLE _ W (hleft p param) (DivisorLegendre.affineY param)
  let z := (π₂).appLE _ W (hright p param) (doubleCoverU q)
  let w := (π₂).appLE _ W (hright p param) (doubleCoverV q)
  let e : k[X] := (1 - Polynomial.X) * (1 - Polynomial.C q * Polynomial.X)
  let c := y * (chartPolynomial f₀ W (correction param p)).eval x
  let i := chartGenericAlgHom f₀ U hne
  let j := chartGenericAlgHom f₀ W hneW
  let d := KaehlerDifferential.D k K
  let omega := productHalfTargetForm p param hΔ W
  have hUgen : genericPoint (X₀) ∈ U :=
    ((genericPoint_spec (X₀)).mem_open_set_iff (U).isOpen).mpr (by simpa using hne)
  have hWgen : genericPoint (X₀) ∈ W :=
    ((genericPoint_spec (X₀)).mem_open_set_iff (W).isOpen).mpr (by simpa using hneW)
  have hneUW : Nonempty ↥(U ⊓ W) := ⟨⟨genericPoint (X₀), hUgen, hWgen⟩⟩
  have hxeq : j x = i (finiteProductLeft p param (affineX param)) := by
    rw [← finiteProductPullLeft_x p param]
    exact (generic_pullback_function_eq f₀ π₁ (hleftFinite p param) (hleft p param)
      hne hneW hneUW (DivisorLegendre.affineX param)).symm
  have hyeq : j y = i (finiteProductLeft p param (affineY param)) := by
    rw [← finiteProductPullLeft_y p param]
    exact (generic_pullback_function_eq f₀ π₁ (hleftFinite p param) (hleft p param)
      hne hneW hneUW (DivisorLegendre.affineY param)).symm
  have hceq : j c = i (finiteProductCorrection p param) := by
    rw [show c = y * (chartPolynomial f₀ W (correction param p)).eval x from rfl, finiteProductCorrection,
      map_mul, map_mul, chartGenericAlgHom_eval, chartGenericAlgHom_eval, hxeq, hyeq]
  have hzw := generic_pullback_legendre_coordinates f₀ q π₂ (finiteProduct_le_second_affine p param)
    (hright p param) hne hneW hneUW
  have hzw' : j z = (i (finiteProductRight p param (affineX q)))⁻¹ ∧
      j w = i (finiteProductRight p param (affineY q)) / (i (finiteProductRight p param (affineX q))) ^ 2 := by
    rw [← finiteProductPullRight_x p param, ← finiteProductPullRight_y p param]
    exact hzw
  have hi : Function.Injective i := @Scheme.germToFunctionField_injective (X₀) _ U hne
  have hs : i (finiteProductRight p param (affineX q)) ≠ 0 := by
    exact (map_ne_zero_iff i hi).mpr (finiteProductRight_x_ne_zero p param)
  have hz : j z ≠ 0 := hzw'.1 ▸ inv_ne_zero hs
  have hw : j w ≠ 0 := by
    have hww : i (finiteProductRight p param (affineY q)) ≠ 0 :=
      (map_ne_zero_iff i hi).mpr (finiteProductRight_y_ne_zero p param)
    rw [hzw'.2]
    rw [pow_two]
    exact div_ne_zero hww (mul_ne_zero hs hs)
  have h2K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap k K).injective.ne h2
  have heval : (chartPolynomial f₀ W e).eval z =
      (π₂).appLE _ W (hright p param) (doubleCoverUnit q) := by
    change (chartPolynomial f₀ W e).eval z = (π₂).appLE _ W (hright p param)
      ((1 - doubleCoverU q) * (1 - DivisorLegendre.constantSection q _ q * doubleCoverU q))
    simp only [map_mul, map_one, map_sub, mixed_chart_constant p param]
    change ((e.map (algebraMap k Γ(X₀, W))).eval z) = (1 - z) * (1 - algebraMap k Γ(X₀, W) q * z)
    simp only [e, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X, map_C,
      eval_mul, eval_sub, eval_one, eval_X, eval_C]
  have he : IsUnit ((chartPolynomial f₀ W e).eval z) := by
    rw [heval]
    exact (isUnit_doubleCoverUnit q).map ((π₂).appLE _ W (hright p param)).hom
  have hw2 : w ^ 2 = z * (chartPolynomial f₀ W e).eval z := by
    rw [heval]
    exact (map_pow ((π₂).appLE _ W (hright p param)).hom _ _).symm.trans
      ((congrArg ((π₂).appLE _ W (hright p param)).hom (doubleCover_equation q)).trans
      (map_mul ((π₂).appLE _ W (hright p param)).hom _ _))
  have ha : IsUnit (1 - x ^ p * z) := by
    have ht := (X₀).toRingedSpace.isUnit_res_basicOpen (finiteInfinityConnectionTest p param)
    change IsUnit (restrictFunction (hW p param) (finiteInfinityConnectionTest p param)) at ht
    have htest : restrictFunction (hW p param) (finiteInfinityConnectionTest p param) =
        (1 - x ^ p * z) * ((π₂).appLE _ W (hright p param) (DivisorLegendre.infinityPartialZ q)) := by
      let phi := ((X₀).presheaf.map (homOfLE (hW p param)).op).hom
      change phi ((1 - finiteInfinityLeftX p param ^ p * r₂ (doubleCoverU q)) *
        r₂ (DivisorLegendre.infinityPartialZ q)) = _
      rw [map_mul, map_sub, map_one, map_mul, map_pow]
      change (1 - (restrictFunction (hW p param) (finiteInfinityLeftX p param)) ^ p *
        restrictFunction (hW p param) (r₂ (doubleCoverU q))) *
        restrictFunction (hW p param) (r₂ (DivisorLegendre.infinityPartialZ q)) = _
      rw [mixed_leftX_restrict p param, mixed_pullRight_restrict p param, mixed_pullRight_restrict p param]
    rw [htest] at ht
    exact isUnit_of_mul_isUnit_left ht
  have hB := finiteInfinityConnectionOpen_boundary p param
  rw [mixed_pullRight_restrict p param] at hB
  let U' := (family q).total.basicOpen (DivisorLegendre.infinityPartialZ q)
  let hU' : U' ≤ DivisorLegendre.infinityOpen q := (family q).total.basicOpen_le _
  let hW' : W ≤ π₂ ⁻¹ᵁ U' := finiteInfinityConnectionOpen_preimage_partial p param
  have hpartial : IsUnit (restrictFunction hU' (DivisorLegendre.infinityPartialZ q)) :=
    (family q).total.toRingedSpace.isUnit_res_basicOpen _
  have hnorm := generic_productHalfTargetForm_infinity p param hΔ h2 hU' hpartial hW' hneW
  have hzapp : (π₂).appLE U' W hW' (restrictFunction hU' (doubleCoverU q)) = z :=
    ConcreteCategory.congr_hom ((π₂).map_appLE hW' (homOfLE hU').op) (doubleCoverU q)
  have hwapp : (π₂).appLE U' W hW' (restrictFunction hU' (doubleCoverV q)) = w :=
    ConcreteCategory.congr_hom ((π₂).map_appLE hW' (homOfLE hU').op) (doubleCoverV q)
  change d (j ((π₂).appLE U' W hW' (restrictFunction hU' (doubleCoverU q)))) =
    -(2 * j ((π₂).appLE U' W hW' (restrictFunction hU' (doubleCoverV q)))) •
      genericForm f₀ W hneW omega at hnorm
  rw [hzapp, hwapp] at hnorm
  obtain ⟨l, l', beta, hbeta⟩ := targetInfinity_exists_local_form f₀ (finiteInfinityConnectionOpen p param)
    hneW IΓ IB (finiteInfinityConnectionOpen_graph p param) e z w (x ^ p) (y ^ p) c omega
    hB hw2 he ha hz hw h2K hnorm
  refine ⟨l, l', beta, ?_⟩
  rw [hbeta]
  congr 1
  have hzi : 1 - (i (finiteProductLeft p param (affineX param))) ^ p * j z ≠ 0 := by
    have hh := (ha.map j.toRingHom).ne_zero
    change j (1 - x ^ p * z) ≠ 0 at hh
    simpa only [map_sub, map_one, map_mul, map_pow, hxeq] using hh
  have hcoef := corrected_coefficient_target_infinity
    (x := i (finiteProductLeft p param (affineX param)))
    (y := i (finiteProductLeft p param (affineY param)))
    (c := i (finiteProductCorrection p param)) p hs hzw'.1 hzw'.2 hzi
  have hωeq : genericForm f₀ W hneW omega = genericForm f₀ U hne (finiteHalfTargetForm p param hΔ) :=
    generic_productHalfTargetForm_eq p param hΔ W U hneW hne
  change ((j w + j (y ^ p) * (j z) ^ 2) / (j z * (1 - j (x ^ p) * j z)) + j c) •
      genericForm f₀ W hneW omega = finiteProductRationalForm p param hΔ hne
  rw [map_pow, map_pow, hxeq, hyeq, hceq, hωeq, ← hcoef]
  simp only [finiteProductRationalForm, map_pow]
  rfl

#print axioms finiteInfinityProduct_exists_local_connection_form

end HartshorneC.DivisorConnection
