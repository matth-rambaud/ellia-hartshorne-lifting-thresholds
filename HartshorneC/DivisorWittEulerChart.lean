module

public import HartshorneC.DivisorWittEulerRow
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.LogarithmicDifferential

/-! The Euler sequence in the affine chart of a nonzero homogeneous
coordinate. The numerator coordinate can vanish on the entire chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ProjTrivialization

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] twistMinusOneFamily

variable (R : Type u) [CommRing R] (n : ℕ) (i j k : Fin (n + 1))

local notation "V" => ProjectiveSpectrum.basicOpen (polyGrading R n) (MvPolynomial.X i)
local notation "r" => chartFracSection R n i j
local notation "b" => invCoordSection R n i (le_refl V)

/-- A chart ratio times the inverse twist frame, in the local fraction
model of sections. -/
def chartRatioInverseFrame : moduleSections (polyGrading R n)
    (twistGrading (polyGrading R n) (-1)) V :=
  ⟨r • (b).val, (moduleSections (polyGrading R n) (twistGrading (polyGrading R n) (-1)) V).smul_mem
    r (b).property⟩

local notation "rb" => chartRatioInverseFrame R n i j

set_option maxHeartbeats 600000 in
private theorem partial_chart_ratio :
    pderivApp R n k V r =
      (if k = j then b else 0) - (if k = i then rb else 0) := by
  classical
  refine Subtype.ext (funext fun x => ?_)
  have hx : MvPolynomial.X i ∈ x.val.asHomogeneousIdeal.toIdeal.primeCompl := x.property
  have hp := pderivApp_apply_of_val_eq_mk R n k V r x hx (chartFracSection_val R n i j x)
  refine hp.trans ?_
  have hsmul : (rb).val x =
      Localization.mk (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R)
        (⟨MvPolynomial.X i, hx⟩ * ⟨MvPolynomial.X i, hx⟩ :
          x.val.asHomogeneousIdeal.toIdeal.primeCompl) := by
    change HomogeneousLocalization.val ((r).val x) * (b).val x = _
    rw [chartFracSection_val]
    change Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i, hx⟩ *
      Localization.mk 1 ⟨MvPolynomial.X i, hx⟩ = _
    rw [Localization.mk_mul, mul_one]
  change _ = ((if k = j then b else 0) - (if k = i then rb else 0) :
    moduleSections (polyGrading R n) (twistGrading (polyGrading R n) (-1)) V).val x
  by_cases hkj : k = j <;> by_cases hki : k = i
  · have hji := hkj.symm.trans hki
    subst k
    subst j
    simp only [MvPolynomial.pderiv_X_self, mul_one, sub_self, Localization.mk_zero, ite_true]
    change 0 = (b).val x - (chartRatioInverseFrame R n i i).val x
    rw [hsmul]
    symm
    apply sub_eq_zero.mpr
    change Localization.mk 1 ⟨MvPolynomial.X i, hx⟩ = _
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))
  · subst k
    simp only [hki, ite_true, ite_false, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (Ne.symm hki), mul_one, mul_zero, sub_zero]
    change Localization.mk (MvPolynomial.X i) _ = (b).val x
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))
  · subst k
    simp only [hkj, ite_true, ite_false, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (Ne.symm hkj), mul_one, mul_zero, zero_sub]
    change Localization.mk (-MvPolynomial.X j) _ = -(rb).val x
    rw [hsmul, Localization.neg_mk]
    exact congrArg (Localization.mk (-MvPolynomial.X j)) (Subtype.ext rfl)
  · simp only [hkj, hki, ite_false, MvPolynomial.pderiv_X_of_ne (Ne.symm hkj),
      MvPolynomial.pderiv_X_of_ne (Ne.symm hki), mul_zero, sub_self, Localization.mk_zero]
    rfl

/-- The (k)-component of the Euler differential of (T_j/T_i) in the
basis (1/T_i) is (delta_{kj} - (T_j/T_i) delta_{ki}). -/
theorem eulerFirstArrow_chart_ratio :
    (biproduct.π (twistMinusOneFamily R n) k).val.app (op V)
      ((eulerFirstArrow R n).val.app (op V)
        ((Scheme.Hom.universalRelativeDerivation (projToSpecCoeff R n)).d r)) =
      (if k = j then b else 0) - (if k = i then rb else 0) := by
  have he : (eulerFirstArrow R n).val.app (op V)
      ((Scheme.Hom.universalRelativeDerivation (projToSpecCoeff R n)).d r) =
    (eulerDerivation R n).d r :=
      PresheafOfModulesOfCommRing.Derivation.congr_d
        (universalRelativeDerivation_postcomp_eulerFirstArrow R n) r
  exact (congrArg ((biproduct.π (twistMinusOneFamily R n) k).val.app (op V))
    (he.trans (eulerDerivation_d R n r))).trans
      ((biproduct_π_eulerDerivation R n k r).trans (partial_chart_ratio R n i j k))

/-- The contraction with (T_j) sends the frame (1/T_i) of the inverse
twist to the chart ratio (T_j/T_i). -/
theorem contraction_invCoord_eq_chart_ratio :
    (contraction R n j ≫ (twistingSheafZeroIsoUnit (polyGrading R n)).hom).val.app
      (op V) b = r := by
  refine Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ ?_)
  change HomogeneousLocalization.val (((twistingSheafZeroIsoUnit (polyGrading R n)).hom.val.app
    (op V) ((contraction R n j).val.app (op V) b)).val x) = _
  rw [val_twistingSheafZeroIsoUnit_hom_apply, contraction_apply, chartFracSection_val]
  change Localization.mk (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) 1 *
    Localization.mk 1 ⟨MvPolynomial.X i, x.property⟩ = _
  rw [Localization.mk_mul, mul_one, one_mul]

#print axioms eulerFirstArrow_chart_ratio
#print axioms contraction_invCoord_eq_chart_ratio

end HartshorneC.WittCurve
