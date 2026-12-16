module

public import HartshorneC.DivisorConnectionFiniteOpen
public import HartshorneC.DivisorConnectionProductDifferential
public import HartshorneC.IncidenceGraphChartBoundary
public import HartshorneC.IncidenceGraphChartFiniteEquation
public import HartshorneC.IncidenceGraphChartFiniteNonzero
public import HartshorneC.IncidenceGraphChartIntegral

/-! The finite product chart of the Legendre Frobenius graph has the connection forms. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphChart
open HartshorneC.IncidenceGraphFrame HartshorneC.OddGraph HartshorneC.IncidenceGraphTwist
open scoped Polynomial KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000

variable (p : ℕ) {k : Type u} [Field k] [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "X₀" => product param q
local notation "f₀" => productProjection param q
local notation "Omega₀" => relativeDifferentials f₀
local notation "U" => finiteProductOpen p param
local notation "V" => (finiteProductOpen p param).val
local notation "x" => finiteProductLeft p param (affineX param)
local notation "y" => finiteProductLeft p param (affineY param)
local notation "z" => finiteProductRight p param (affineX q)
local notation "w" => finiteProductRight p param (affineY q)
local notation "IΓ" => (relativeFrobeniusGraph p k param).ker
local notation "IB" => boundary param q

/-- The cubic transported from the target is the polynomial over the chart's
chosen ground-field algebra. -/
theorem finiteProductCubic_eq_chartPolynomial [IsIntegral (X₀)] :
    finiteProductCubic p param = chartPolynomial f₀ V (OddLegendre.cubic q) := by
  have hc : finiteProductConstants p param = (Scheme.ΓSpecIso (.of k)).inv ≫ (f₀).appLE ⊤ V le_top := by
    rw [finiteProductConstants, DivisorLegendre.baseToSections, finiteProductPullRight, Category.assoc,
      Scheme.Hom.appLE_comp_appLE, productProjection_eq_snd]
  unfold finiteProductCubic chartPolynomial
  rw [hc]
  rfl

/-- The coefficient of the regular correction on the finite chart. -/
def finiteProductCorrection [IsIntegral (X₀)] : Γ(X₀, V) :=
  y * (chartPolynomial f₀ V (correction param p)).eval x

/-- The finite restriction of the pulled-back form `dx₂/(2y₂)`. -/
def finiteHalfTargetForm [IsIntegral (X₀)] (hΔ : IsUnit (curve q).Δ) : (Omega₀).val.obj (op V) :=
  letI := chartAlgebra f₀ V
  algebraMap k Γ(X₀, V) (2⁻¹ : k) •
    restrictSection Omega₀ (le_top : V ≤ ⊤) (productTargetDifferential p param hΔ)

theorem finiteHalfTargetForm_generic [IsIntegral (X₀)] (hΔ : IsUnit (curve q).Δ) (hne : Nonempty V)
    (h2 : (2 : k) ≠ 0) :
    letI := genericSpecAlgebra f₀
    KaehlerDifferential.D k (X₀).functionField (chartGenericAlgHom f₀ V hne z) =
      (2 * chartGenericAlgHom f₀ V hne w) • genericForm f₀ V hne (finiteHalfTargetForm p param hΔ) := by
  let := genericSpecAlgebra f₀
  let := chartAlgebra f₀ V
  let phi := chartGenericAlgHom f₀ V hne
  let omega := restrictSection Omega₀ (le_top : V ≤ ⊤) (productTargetDifferential p param hΔ)
  have hz : (universalRelativeDerivation f₀).d z = w • omega :=
    (productTargetDifferential_finite p param hΔ).symm
  change KaehlerDifferential.D k (X₀).functionField (phi z) =
    (2 * phi w) • genericForm f₀ V hne (algebraMap k Γ(X₀, V) (2⁻¹ : k) • omega)
  have hd : genericForm f₀ V hne ((universalRelativeDerivation f₀).d z) =
      KaehlerDifferential.D k (X₀).functionField (phi z) := genericForm_d f₀ V hne z
  have hg (a : Γ(X₀, V)) : genericForm f₀ V hne (a • omega) = phi a • genericForm f₀ V hne omega :=
    genericForm_smul f₀ V hne a omega
  rw [← hd, hz, hg, hg, phi.commutes, map_inv₀, map_ofNat, smul_smul]
  have ht : (2 : (X₀).functionField) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap k (X₀).functionField).injective.ne h2
  rw [show 2 * phi w * (2 : (X₀).functionField)⁻¹ = phi w by
    rw [mul_comm (2 : (X₀).functionField), mul_assoc, mul_inv_cancel₀ ht, mul_one]]

/-- The corrected rational graph differential read on the finite product chart. -/
def finiteProductRationalForm [IsIntegral (X₀)] (hΔ : IsUnit (curve q).Δ) (hne : Nonempty V) :
    letI := genericSpecAlgebra f₀
    Ω[(X₀).functionField⁄k] :=
  letI := genericSpecAlgebra f₀
  let phi := chartGenericAlgHom f₀ V hne
  ((phi w + phi (y ^ p)) / (phi z - phi (x ^ p)) + phi (finiteProductCorrection p param)) •
    genericForm f₀ V hne (finiteHalfTargetForm p param hΔ)

/-- Every point of the finite product chart has an affine neighborhood where
the corrected rational differential has the required regular local form on
the graph difference. -/
theorem finiteProduct_exists_local_connection_form [IsAlgClosed k] [IsIntegral (X₀)]
    [IsSeparated (family q).map]
    (hΔ : IsUnit (curve q).Δ) (h2 : (2 : k) ≠ 0) (hne : Nonempty V)
    (P : X₀) (hP : P ∈ V) :
    letI := genericSpecAlgebra f₀
    ∃ (W : (X₀).affineOpens) (hW : P ∈ W.val) (a : LocalEquation IΓ W) (b : LocalEquation IB W)
      (beta : (Omega₀).val.obj (op W.val)),
        let hneW : Nonempty W.val := ⟨⟨P, hW⟩⟩
        genericForm f₀ W.val hneW beta = finiteProductRationalForm p param hΔ hne -
          rationalDlog (KaehlerDifferential.D k (X₀).functionField)
            (equationInFunctionField a hneW / equationInFunctionField b hneW) := by
  have hw := finiteProductRight_equation p param
  have hy := finiteProductLeft_pow_equation p param
  have hJac := finiteProduct_jacobian p param hΔ
  rw [finiteProductCubic_eq_chartPolynomial] at hw hy hJac
  obtain ⟨j, hj⟩ := exists_graphEquationChart_mem U (chartPolynomial f₀ V (OddLegendre.cubic q))
    z (x ^ p) w (y ^ p) hJac P hP
  have hB : (IB).ideal U = ⊤ :=
    boundary_ideal_targetFiniteProductOpen param q (affineChart param) (affineChart_projection param)
  obtain ⟨hz, hwy⟩ := finiteProduct_diff_ne_zero p param
  have hw₀ := finiteProductRight_y_ne_zero p param
  obtain ⟨a, b, beta, hbeta⟩ := finiteChart_exists_form_on_basicOpen f₀ p U IΓ IB (OddLegendre.cubic q)
    z x w y (finiteProductCorrection p param) (finiteHalfTargetForm p param hΔ) hne
    (relativeFrobeniusGraph_ideal_finiteProductOpen p param) hB hw hy hz hwy hw₀ h2
    (finiteHalfTargetForm_generic p param hΔ hne h2) j ⟨⟨P, hj⟩⟩
  exact ⟨_, hj, a, b, beta, hbeta⟩

#print axioms finiteProduct_exists_local_connection_form

end HartshorneC.DivisorConnection
