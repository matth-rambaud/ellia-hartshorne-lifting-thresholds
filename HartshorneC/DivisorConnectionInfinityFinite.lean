module

public import HartshorneC.DivisorConnectionMixedChartOpens
public import HartshorneC.DivisorConnectionFiniteLegendre
public import HartshorneC.DivisorConnectionInfinityLocalForms
public import HartshorneC.DivisorConnectionProductCoordinates
public import HartshorneC.DivisorConnectionProductHalfForm
public import HartshorneC.DivisorConnectionRationalCoordinates
public import HartshorneC.IncidenceGraphChartMixedInfinity

/-! The connection form on the infinity-source, finite-target product chart. -/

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
local notation "W₀" => (infinityFiniteProductOpen p param).val

/-- The selected basic open of the infinity-finite product chart misses the graph. -/
abbrev infinityFiniteConnectionOpen : (X₀).affineOpens :=
  (X₀).affineBasicOpen (infinityFiniteRightX p param * infinityFiniteLeftU p param ^ p - 1)

local notation "W" => (infinityFiniteConnectionOpen p param).val

theorem finiteProductLeft_chart_equation [IsIntegral (X₀)] :
    finiteProductLeft p param (affineY param) ^ 2 =
      (chartPolynomial f₀ U (OddLegendre.cubic param)).eval (finiteProductLeft p param (affineX param)) := by
  have hc : finiteProductConstants p param = (Scheme.ΓSpecIso (.of k)).inv ≫ (f₀).appLE ⊤ U le_top := by
    rw [finiteProductConstants, DivisorLegendre.baseToSections, finiteProductPullRight, Category.assoc,
      Scheme.Hom.appLE_comp_appLE, ← productProjection_eq_snd]
  simpa only [hc, chartPolynomial, chartAlgebra, RingHom.algebraMap_toAlgebra]
    using finiteProductLeft_equation p param

/-- The selected infinity-finite basic open is disjoint from the graph. -/
theorem infinityFiniteConnectionOpen_graph [PerfectRing k p] [IsSeparated (family q).map] :
    (IΓ).ideal (infinityFiniteConnectionOpen p param) = ⊤ :=
  ideal_basicOpen_eq_top_of_mem IΓ (infinityFiniteProductOpen p param) _ (infinityFiniteProduct_graph_mem p param)

/-- The selected infinity-finite basic open is disjoint from the boundary. -/
theorem infinityFiniteConnectionOpen_boundary [IsSeparated (family q).map] :
    (IB).ideal (infinityFiniteConnectionOpen p param) = ⊤ := by
  have h : (IB).ideal (infinityFiniteProductOpen p param) = ⊤ :=
    boundary_ideal_targetFiniteProductOpen param q (chartY (curve param)) (chartY_projectionOf (curve param))
  apply ideal_basicOpen_eq_top_of_mem
  simp [h]

/-- On the infinity-finite chart the source-infinity correction makes the
fixed rational connection form regular. -/
theorem infinityFiniteProduct_exists_local_connection_form [PerfectRing k p]
    [IsIntegral (X₀)] [IsSeparated (family q).map]
    (hΔ : IsUnit (curve q).Δ) (hp₂ : p ≠ 2)
    (hasse : (OddLegendre.cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (hne : Nonempty U) (hneW : Nonempty W) :
    letI := genericSpecAlgebra f₀
    ∃ (l : LocalEquation IΓ (infinityFiniteConnectionOpen p param))
      (l' : LocalEquation IB (infinityFiniteConnectionOpen p param)) (beta : (Ω₀).val.obj (op W)),
      genericForm f₀ W hneW beta = finiteProductRationalForm p param hΔ hne -
        rationalDlog (KaehlerDifferential.D k K)
          (equationInFunctionField l hneW / equationInFunctionField l' hneW) := by
  let := genericSpecAlgebra f₀
  let := chartAlgebra f₀ W
  let := chartAlgebra f₀ U
  let r := infinityFiniteRightX p param * infinityFiniteLeftU p param ^ p - 1
  let hW : W ≤ W₀ := (X₀).basicOpen_le r
  let hleft₀ : W₀ ≤ π₁ ⁻¹ᵁ DivisorLegendre.infinityOpen param :=
    productSpecOpen_le_fst_preimage _ _ _ _ (chartY_projectionOf (curve param)) (affineChart_projection q)
  let hright₀ : W₀ ≤ π₂ ⁻¹ᵁ DivisorLegendre.affineOpen q :=
    productSpecOpen_le_snd_preimage _ _ _ _ (chartY_projectionOf (curve param)) (affineChart_projection q)
  let hleft : W ≤ π₁ ⁻¹ᵁ DivisorLegendre.infinityOpen param := hW.trans hleft₀
  let hright : W ≤ π₂ ⁻¹ᵁ DivisorLegendre.affineOpen q := hW.trans hright₀
  let hsU : U ≤ π₁ ⁻¹ᵁ DivisorLegendre.affineOpen param :=
    productSpecOpen_le_fst_preimage _ _ _ _ (affineChart_projection param) (affineChart_projection q)
  let u := (π₁).appLE _ W hleft (doubleCoverU param)
  let v := (π₁).appLE _ W hleft (doubleCoverV param)
  let s := (π₂).appLE _ W hright (DivisorLegendre.affineX q)
  let t := (π₂).appLE _ W hright (DivisorLegendre.affineY q)
  let x := finiteProductLeft p param (affineX param)
  let y := finiteProductLeft p param (affineY param)
  let z := finiteProductRight p param (affineX q)
  let w := finiteProductRight p param (affineY q)
  let c := finiteProductCorrection p param
  let rho := v * (chartPolynomial f₀ W (infinityRemainder param p)).eval u
  let i := chartGenericAlgHom f₀ U hne
  let j := chartGenericAlgHom f₀ W hneW
  let d := KaehlerDifferential.D k K
  let omega := productHalfTargetForm p param hΔ W
  have hUgen : genericPoint (X₀) ∈ U :=
    ((genericPoint_spec (X₀)).mem_open_set_iff (U).isOpen).mpr (by simpa using hne)
  have hWgen : genericPoint (X₀) ∈ W :=
    ((genericPoint_spec (X₀)).mem_open_set_iff (W).isOpen).mpr (by simpa using hneW)
  have hneUW : Nonempty ↥(U ⊓ W) := ⟨⟨genericPoint (X₀), hUgen, hWgen⟩⟩
  have hx : i x ≠ 0 :=
    (map_ne_zero_iff i (@Scheme.germToFunctionField_injective (X₀) _ U hne)).mpr
      (finiteProductLeft_x_ne_zero p param)
  have huv := generic_pullback_legendre_coordinates f₀ param π₁ hsU hleft hne hneW hneUW
  have huv' : j u = (i x)⁻¹ ∧ j v = i y / (i x) ^ 2 := by
    change j u = (i (finiteProductLeft p param (affineX param)))⁻¹ ∧
      j v = i (finiteProductLeft p param (affineY param)) / (i (finiteProductLeft p param (affineX param))) ^ 2
    rw [← finiteProductPullLeft_x p param, ← finiteProductPullLeft_y p param]
    exact huv
  have hseq : j s = i z := by
    change j s = i (finiteProductRight p param (affineX q))
    rw [← finiteProductPullRight_x p param]
    exact (generic_pullback_function_eq f₀ π₂ (finiteProduct_le_second_affine p param) hright
      hne hneW hneUW (DivisorLegendre.affineX q)).symm
  have hteq : j t = i w := by
    change j t = i (finiteProductRight p param (affineY q))
    rw [← finiteProductPullRight_y p param]
    exact (generic_pullback_function_eq f₀ π₂ (finiteProduct_le_second_affine p param) hright
      hne hneW hneUW (DivisorLegendre.affineY q)).symm
  have hy : (i y) ^ 2 = (OddLegendre.cubic param).eval₂ (algebraMap k K) (i x) := by
    have he := congrArg i (finiteProductLeft_chart_equation p param)
    rw [map_pow] at he
    exact he.trans (chartGenericAlgHom_eval f₀ U hne (OddLegendre.cubic param) x)
  have hcor := legendre_principal_part (algebraMap k K) param p Fact.out hp₂ hasse (i x) (i y) hx hy
  have hrho : j rho = (i y) ^ p / (i x) ^ p - i c := by
    change j (v * (chartPolynomial f₀ W (infinityRemainder param p)).eval u) =
      (i y) ^ p / (i x) ^ p - i (y * (chartPolynomial f₀ U (correction param p)).eval x)
    rw [map_mul, map_mul, chartGenericAlgHom_eval, chartGenericAlgHom_eval, huv'.1, huv'.2]
    exact hcor.symm
  have hau : j u ≠ 0 := by rw [huv'.1]; exact inv_ne_zero hx
  have ha' : j u ^ p ≠ 0 := ((isUnit_iff_ne_zero.mpr hau).pow p).ne_zero
  have ha : j (u ^ p) ≠ 0 := by rw [map_pow]; exact ha'
  have has : IsUnit (u ^ p * s - 1) := by
    have htu := (X₀).toRingedSpace.isUnit_res_basicOpen r
    change IsUnit (restrictFunction hW r) at htu
    let phi := ((X₀).presheaf.map (homOfLE hW).op).hom
    change IsUnit (phi (infinityFiniteRightX p param * infinityFiniteLeftU p param ^ p - 1)) at htu
    have hss : phi (infinityFiniteRightX p param) = s :=
      ConcreteCategory.congr_hom ((π₂).appLE_map hright₀ (homOfLE hW).op) (DivisorLegendre.affineX q)
    have huu : phi (infinityFiniteLeftU p param) = u :=
      ConcreteCategory.congr_hom ((π₁).appLE_map hleft₀ (homOfLE hW).op) (doubleCoverU param)
    rw [map_sub, map_mul, map_pow, map_one, hss, huu, mul_comm] at htu
    exact htu
  obtain ⟨l, l', beta, hbeta⟩ := sourceInfinity_exists_local_form f₀ (infinityFiniteConnectionOpen p param)
    hneW IΓ IB (infinityFiniteConnectionOpen_graph p param) (infinityFiniteConnectionOpen_boundary p param)
    (u ^ p) (v ^ p) s t rho omega ha has
  refine ⟨l, l', beta, ?_⟩
  rw [hbeta]
  congr 1
  have has' : j u ^ p * i z - 1 ≠ 0 := by
    have hh := (has.map j.toRingHom).ne_zero
    change j (u ^ p * s - 1) ≠ 0 at hh
    simpa only [map_sub, map_one, map_mul, map_pow, hseq] using hh
  have hcoef := corrected_coefficient_source_infinity p hx huv'.1 huv'.2 has' hrho (t := i w)
  have hωeq : genericForm f₀ W hneW omega = genericForm f₀ U hne (finiteHalfTargetForm p param hΔ) :=
    generic_productHalfTargetForm_eq p param hΔ W U hneW hne
  change ((j t + j (v ^ p) / (j (u ^ p)) ^ 2) / (j s - (j (u ^ p))⁻¹) +
    j (v ^ p) / j (u ^ p) - j rho) • genericForm f₀ W hneW omega = finiteProductRationalForm p param hΔ hne
  simp only [map_pow, hseq, hteq, hωeq]
  rw [source_infinity_rational_coefficient _ _ _ _ ha' has', ← hcoef]
  simp only [finiteProductRationalForm, map_pow]
  rfl

#print axioms infinityFiniteProduct_exists_local_connection_form

end HartshorneC.DivisorConnection
