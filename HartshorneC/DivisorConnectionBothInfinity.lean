module

public import HartshorneC.DivisorConnectionInfinityOpen
public import HartshorneC.DivisorConnectionInfinityFinite

/-! The connection form at the intersection of the graph and the boundary. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Hom HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphChart
open HartshorneC.IncidenceGraphFrame HartshorneC.OddGraph HartshorneC.IncidenceGraphTwist
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped Polynomial KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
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
local notation "Uii" => (infinityProductOpen p param).val
local notation "W" => (bothInfinityConnectionOpen p param).val
local notation "r₁" => infinityProductPullLeft p param
local notation "r₂" => targetInfinityPullRight param q (chartY (curve param)) (chartY_projectionOf (curve param))
local notation "c₂" => targetInfinityConstants param q (chartY (curve param)) (chartY_projectionOf (curve param))
local notation "e" => targetInfinityFactor q
local notation "G" => (targetInfinityCubic q).map c₂
local notation "partialZ" => DivisorLegendre.infinityPartialZ q
local notation "hW" => bothInfinityConnectionOpen_le p param
local notation "res" => restrictFunction hW

private theorem targetConstants_eq [IsIntegral (X₀)] :
    letI := chartAlgebra f₀ Uii
    c₂ = algebraMap k Γ(X₀, Uii) := by
  let := chartAlgebra f₀ Uii
  ext a
  change (DivisorLegendre.baseToSections (family q).map (DivisorLegendre.infinityOpen q) ≫ r₂).hom a = _
  rw [DivisorLegendre.baseToSections, Category.assoc, targetInfinityPullRight,
    Scheme.Hom.appLE_comp_appLE, ← productProjection_eq_snd]
  rfl

/-- The selected simultaneous-infinity open has the regular form computed
from the same rational connection used on the finite chart. -/
theorem bothInfinityProduct_exists_local_connection_form [IsAlgClosed k] [PerfectRing k p]
    [IsIntegral (X₀)] [IsSeparated (family q).map]
    (hΔ : IsUnit (curve q).Δ) (h2 : (2 : k) ≠ 0) (hp₂ : p ≠ 2)
    (hasse : (OddLegendre.cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (hne : Nonempty U) (hneW : Nonempty W)
    (hb₀ : (r₁ (doubleCoverV param) ^ p) ^ 2 = (G).eval (r₁ (doubleCoverU param) ^ p)) :
    letI := genericSpecAlgebra f₀
    ∃ (l : LocalEquation IΓ (bothInfinityConnectionOpen p param))
      (l' : LocalEquation IB (bothInfinityConnectionOpen p param)) (beta : (Ω₀).val.obj (op W)),
      genericForm f₀ W hneW beta = finiteProductRationalForm p param hΔ hne -
        rationalDlog (KaehlerDifferential.D k K)
          (equationInFunctionField l hneW / equationInFunctionField l' hneW) := by
  let := genericSpecAlgebra f₀
  let := chartAlgebra f₀ W
  let := chartAlgebra f₀ U
  let := chartAlgebra f₀ Uii
  let phi := ((X₀).presheaf.map (homOfLE hW).op).hom
  let u := res (r₁ (doubleCoverU param))
  let v := res (r₁ (doubleCoverV param))
  let z := res (r₂ (doubleCoverU q))
  let w := res (r₂ (doubleCoverV q))
  let a := u ^ p
  let b := v ^ p
  let x := finiteProductLeft p param (affineX param)
  let y := finiteProductLeft p param (affineY param)
  let s := finiteProductRight p param (affineX q)
  let t := finiteProductRight p param (affineY q)
  let c := finiteProductCorrection p param
  let rho := v * (chartPolynomial f₀ W (infinityRemainder param p)).eval u
  let i := chartGenericAlgHom f₀ U hne
  let j := chartGenericAlgHom f₀ W hneW
  let d := KaehlerDifferential.D k K
  let omega := productHalfTargetForm p param hΔ W
  let hf₁ : U ≤ π₁ ⁻¹ᵁ DivisorLegendre.affineOpen param :=
    productSpecOpen_le_fst_preimage _ _ _ _ (affineChart_projection param) (affineChart_projection q)
  let hf₂ := finiteProduct_le_second_affine p param
  let hi₁ : Uii ≤ π₁ ⁻¹ᵁ DivisorLegendre.infinityOpen param :=
    productSpecOpen_le_fst_preimage _ _ _ _ (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))
  let hi₂ : Uii ≤ π₂ ⁻¹ᵁ DivisorLegendre.infinityOpen q :=
    productSpecOpen_le_snd_preimage _ _ _ _ (chartY_projectionOf (curve param)) (chartY_projectionOf (curve q))
  have hres₁ (r : Γ((family param).total, DivisorLegendre.infinityOpen param)) :
      res (r₁ r) = (π₁).appLE _ W ((hW).trans hi₁) r :=
    ConcreteCategory.congr_hom ((π₁).appLE_map hi₁ (homOfLE hW).op) r
  have hres₂ (r : Γ((family q).total, DivisorLegendre.infinityOpen q)) :
      res (r₂ r) = (π₂).appLE _ W ((hW).trans hi₂) r :=
    ConcreteCategory.congr_hom ((π₂).appLE_map hi₂ (homOfLE hW).op) r
  have hUgen : genericPoint (X₀) ∈ U :=
    ((genericPoint_spec (X₀)).mem_open_set_iff (U).isOpen).mpr (by simpa using hne)
  have hWgen : genericPoint (X₀) ∈ W :=
    ((genericPoint_spec (X₀)).mem_open_set_iff (W).isOpen).mpr (by simpa using hneW)
  have hneUW : Nonempty ↥(U ⊓ W) := ⟨⟨genericPoint (X₀), hUgen, hWgen⟩⟩
  have hi : Function.Injective i := @Scheme.germToFunctionField_injective (X₀) _ U hne
  have hx : i x ≠ 0 := (map_ne_zero_iff i hi).mpr (finiteProductLeft_x_ne_zero p param)
  have hs : i s ≠ 0 := (map_ne_zero_iff i hi).mpr (finiteProductRight_x_ne_zero p param)
  have ht : i t ≠ 0 := (map_ne_zero_iff i hi).mpr (finiteProductRight_y_ne_zero p param)
  have huv : j u = (i x)⁻¹ ∧ j v = i y / (i x) ^ 2 := by
    change j (res (r₁ (doubleCoverU param))) = (i x)⁻¹ ∧
      j (res (r₁ (doubleCoverV param))) = i y / (i x) ^ 2
    rw [hres₁, hres₁, show x = _ from (finiteProductPullLeft_x p param).symm,
      show y = _ from (finiteProductPullLeft_y p param).symm]
    exact generic_pullback_legendre_coordinates f₀ param π₁ hf₁ ((hW).trans hi₁) hne hneW hneUW
  have hzw : j z = (i s)⁻¹ ∧ j w = i t / (i s) ^ 2 := by
    change j (res (r₂ (doubleCoverU q))) = (i s)⁻¹ ∧
      j (res (r₂ (doubleCoverV q))) = i t / (i s) ^ 2
    rw [hres₂, hres₂, show s = _ from (finiteProductPullRight_x p param).symm,
      show t = _ from (finiteProductPullRight_y p param).symm]
    exact generic_pullback_legendre_coordinates f₀ q π₂ hf₂ ((hW).trans hi₂) hne hneW hneUW
  have hy : (i y) ^ 2 = (OddLegendre.cubic param).eval₂ (algebraMap k K) (i x) := by
    have he := congrArg i (finiteProductLeft_chart_equation p param)
    rw [map_pow] at he
    exact he.trans (chartGenericAlgHom_eval f₀ U hne (OddLegendre.cubic param) x)
  have hcor := legendre_principal_part (algebraMap k K) param p Fact.out hp₂ hasse (i x) (i y) hx hy
  have hrho : j rho = (i y) ^ p / (i x) ^ p - i c := by
    change j (v * (chartPolynomial f₀ W (infinityRemainder param p)).eval u) =
      (i y) ^ p / (i x) ^ p - i (y * (chartPolynomial f₀ U (correction param p)).eval x)
    rw [map_mul, map_mul, chartGenericAlgHom_eval, chartGenericAlgHom_eval, huv.1, huv.2]
    exact hcor.symm
  have hz : j z ≠ 0 := by rw [hzw.1]; exact inv_ne_zero hs
  have hw : j w ≠ 0 := by rw [hzw.2, pow_two]; exact div_ne_zero ht (mul_ne_zero hs hs)
  have hza : j z ≠ j a := by
    have hdiff : s - x ^ p ≠ 0 := (finiteProduct_diff_ne_zero p param).1
    have hd : i s ≠ i x ^ p := by
      intro he
      apply hdiff
      apply sub_eq_zero.mpr
      apply hi
      rw [map_pow]
      exact he
    change j z ≠ j (u ^ p)
    rw [map_pow, hzw.1, huv.1, inv_pow]
    exact fun h => hd (inv_injective h)
  have h2K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap k K).injective.ne h2
  have hmapC : phi.comp c₂ = algebraMap k Γ(X₀, W) := by
    rw [targetConstants_eq p param]
    ext r
    exact restrict_chartAlgebraMap f₀ hW r
  have hmap : (G).map phi = Polynomial.X * chartPolynomial f₀ W e := by
    rw [Polynomial.map_map, hmapC, targetInfinityCubic, Polynomial.map_mul, Polynomial.map_X]
  have hmap_eval (l : Γ(X₀, Uii)) : phi ((G).eval l) = (phi l) * (chartPolynomial f₀ W e).eval (phi l) := by
    rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, hmap, eval_mul, eval_X]
  have hw₀ : r₂ (doubleCoverV q) ^ 2 = (G).eval (r₂ (doubleCoverU q)) :=
    targetInfinityCubic_equation param q (chartY (curve param)) (chartY_projectionOf (curve param))
  have hw₂ : w ^ 2 = z * (chartPolynomial f₀ W e).eval z := by
    have hh := congrArg phi hw₀
    rw [map_pow, hmap_eval] at hh
    exact hh
  have hb₂ : b ^ 2 = a * (chartPolynomial f₀ W e).eval a := by
    have hh := congrArg phi hb₀
    rw [map_pow, map_pow, hmap_eval, map_pow] at hh
    exact hh
  have he : IsUnit ((chartPolynomial f₀ W e).eval z) := by
    have hh := (isUnit_targetInfinityFactor_eval param q (chartY (curve param))
      (chartY_projectionOf (curve param))).map phi
    rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, hmapC] at hh
    exact hh
  have hD : IsUnit ((secant (Polynomial.X * chartPolynomial f₀ W e) a).eval z) := by
    have hh := (X₀).toRingedSpace.isUnit_res_basicOpen (bothInfinityConnectionTest p param)
    change IsUnit (phi ((secant G (r₁ (doubleCoverU param) ^ p)).eval (r₂ (doubleCoverU q)) * r₂ partialZ)) at hh
    rw [map_mul] at hh
    have hunit := isUnit_of_mul_isUnit_left hh
    rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, secant,
      Polynomial.map_divByMonic phi (monic_X_sub_C _), hmap, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, map_pow] at hunit
    exact hunit
  have hwb : j w ≠ j b := by
    have rel := congrArg j (graph_relation (Polynomial.X * chartPolynomial f₀ W e) z a w b
      (by simpa only [eval_mul, eval_X] using hw₂) (by simpa only [eval_mul, eval_X] using hb₂))
    simp only [map_mul, map_sub, map_add] at rel
    intro h
    rw [h, sub_self, zero_mul] at rel
    exact (mul_ne_zero (sub_ne_zero.mpr hza) (hD.map j.toRingHom).ne_zero) rel.symm
  have hΓ := bothInfinityConnectionOpen_graph p param hb₀
  change (IΓ).ideal (bothInfinityConnectionOpen p param) = Ideal.span {w - phi (r₁ (doubleCoverV param) ^ p)} at hΓ
  rw [map_pow] at hΓ
  let U' := (family q).total.basicOpen partialZ
  let hU' : U' ≤ DivisorLegendre.infinityOpen q := (family q).total.basicOpen_le _
  let hW' : W ≤ π₂ ⁻¹ᵁ U' := bothInfinityConnectionOpen_preimage_partial p param
  have hpartial : IsUnit (restrictFunction hU' partialZ) := (family q).total.toRingedSpace.isUnit_res_basicOpen _
  have hnorm := generic_productHalfTargetForm_infinity p param hΔ h2 hU' hpartial hW' hneW
  have hzapp : (π₂).appLE U' W hW' (restrictFunction hU' (doubleCoverU q)) = z := by
    rw [show z = res (r₂ (doubleCoverU q)) from rfl, hres₂]
    exact ConcreteCategory.congr_hom ((π₂).map_appLE hW' (homOfLE hU').op) (doubleCoverU q)
  have hwapp : (π₂).appLE U' W hW' (restrictFunction hU' (doubleCoverV q)) = w := by
    rw [show w = res (r₂ (doubleCoverV q)) from rfl, hres₂]
    exact ConcreteCategory.congr_hom ((π₂).map_appLE hW' (homOfLE hU').op) (doubleCoverV q)
  change d (j ((π₂).appLE U' W hW' (restrictFunction hU' (doubleCoverU q)))) =
    -(2 * j ((π₂).appLE U' W hW' (restrictFunction hU' (doubleCoverV q)))) •
      genericForm f₀ W hneW omega at hnorm
  rw [hzapp, hwapp] at hnorm
  obtain ⟨l, l', beta, hbeta⟩ := bothInfinity_exists_local_form f₀ p (bothInfinityConnectionOpen p param)
    hneW IΓ IB e z a w b v rho omega hΓ (bothInfinityConnectionOpen_boundary p param) rfl
    hw₂ hb₂ he hD hz hw hza hwb h2K hnorm
  refine ⟨l, l', beta, ?_⟩
  rw [hbeta]
  congr 1
  have hza' : j z ≠ j u ^ p := by simpa only [show a = u ^ p from rfl, map_pow] using hza
  have hcoef := corrected_coefficient_both_infinity p hx hs huv.1 huv.2 hzw.1 hzw.2 hza' hrho
  have hωeq : genericForm f₀ W hneW omega = genericForm f₀ U hne (finiteHalfTargetForm p param hΔ) :=
    generic_productHalfTargetForm_eq p param hΔ W U hneW hne
  change (j w / j z - (j w + j (v ^ p)) / (j z - j (u ^ p)) - j rho) •
      genericForm f₀ W hneW omega = finiteProductRationalForm p param hΔ hne
  simp only [map_pow, hωeq, ← hcoef, finiteProductRationalForm]
  rfl

#print axioms bothInfinityProduct_exists_local_connection_form

end HartshorneC.DivisorConnection
