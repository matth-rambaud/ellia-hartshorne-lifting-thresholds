module

public import HartshorneC.DivisorWittCechCarry
public import HartshorneC.DivisorWittDifferentialFrame

/-! Changes of frame for the actual relative differentials and the
restriction of their coefficient derivatives. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false

variable {X S : Scheme.{u}} (p : X ⟶ S) {U W : X.Opens}

local notation "Ω" => Scheme.Hom.relativeDifferentials p

/-- The coefficient of the universal derivation in a given frame. -/
def differentialCoefficient (E : Γ(Ω, U) ≃ₗ[Γ(X, U)] Γ(X, U)) : Γ(X, U) →+ Γ(X, U) where
  toFun a := E ((Scheme.Hom.universalRelativeDerivation p).d a)
  map_zero' := by
    rw [map_zero]
    exact E.toLinearMap.map_zero
  map_add' a b := by
    rw [map_add]
    exact E.toLinearMap.map_add _ _

/-- The coefficient of the universal derivation satisfies the product rule. -/
theorem differentialCoefficient_leibniz (E : Γ(Ω, U) ≃ₗ[Γ(X, U)] Γ(X, U)) (a b : Γ(X, U)) :
    differentialCoefficient p E (a * b) = differentialCoefficient p E a * b +
      a * differentialCoefficient p E b := by
  change E ((Scheme.Hom.universalRelativeDerivation p).d (a * b)) = _
  let d := Scheme.Hom.universalRelativeDerivation p
  exact (congrArg E (d.d_mul a b)).trans ((E.toLinearMap.map_add _ _).trans
    ((congrArg₂ (· + ·) (E.toLinearMap.map_smul a (d.d b))
      (E.toLinearMap.map_smul b (d.d a))).trans (by
        change a * differentialCoefficient p E b + b * differentialCoefficient p E a = _
        ring)))

/-- If the differential of a parameter has coefficient one, the
coefficient derivative reconstructs the differential. -/
theorem differential_eq_coefficient_smul (E : Γ(Ω, U) ≃ₗ[Γ(X, U)] Γ(X, U))
    (z : Γ(X, U)) (hz : differentialCoefficient p E z = 1) (a : Γ(X, U)) :
    (Scheme.Hom.universalRelativeDerivation p).d a =
      differentialCoefficient p E a • (Scheme.Hom.universalRelativeDerivation p).d z := by
  apply E.injective
  exact (((congrArg (differentialCoefficient p E a * ·) hz).trans (mul_one _)).symm).trans
    (E.toLinearMap.map_smul _ _).symm

/-- Restricting the parameter frame and then taking the derivative of a
restricted function gives the restriction of the original coefficient. -/
theorem differentialCoefficient_restrict (h : W ≤ U)
    (E : Γ(Ω, U) ≃ₗ[Γ(X, U)] Γ(X, U)) (E' : Γ(Ω, W) ≃ₗ[Γ(X, W)] Γ(X, W))
    (z : Γ(X, U)) (hz : differentialCoefficient p E z = 1)
    (hz' : differentialCoefficient p E' (restrictFunction h z) = 1) (a : Γ(X, U)) :
    differentialCoefficient p E' (restrictFunction h a) =
      restrictFunction h (differentialCoefficient p E a) := by
  have hn (r : Γ(X, U)) : (Scheme.Hom.universalRelativeDerivation p).d (restrictFunction h r) =
      restrictSection h ((Scheme.Hom.universalRelativeDerivation p).d r) :=
    (Scheme.Hom.universalRelativeDerivation p).d_map (homOfLE h).op r
  calc
    _ = E' (restrictSection h ((Scheme.Hom.universalRelativeDerivation p).d a)) := congrArg E' (hn a)
    _ = E' (restrictSection h
        (differentialCoefficient p E a • (Scheme.Hom.universalRelativeDerivation p).d z)) :=
      congrArg (fun s => E' (restrictSection h s)) (differential_eq_coefficient_smul p E z hz a)
    _ = restrictFunction h (differentialCoefficient p E a) •
        E' (restrictSection h ((Scheme.Hom.universalRelativeDerivation p).d z)) := by
      rw [show restrictSection h
            (differentialCoefficient p E a • (Scheme.Hom.universalRelativeDerivation p).d z) =
          restrictFunction h (differentialCoefficient p E a) •
            restrictSection h ((Scheme.Hom.universalRelativeDerivation p).d z) from
          (Scheme.Hom.relativeDifferentials p).val.map_smul (homOfLE h).op _ _]
      exact E'.toLinearMap.map_smul _ _
    _ = _ := by
      rw [← hn]
      exact (congrArg (restrictFunction h (differentialCoefficient p E a) * ·) hz').trans
        (mul_one _)

/-- The Jacobian of two parameters is the transition function of their
geometric differential frames. -/
theorem differential_parameter_change (E E' : Γ(Ω, U) ≃ₗ[Γ(X, U)] Γ(X, U))
    (z Z : Γ(X, U)) (hz : differentialCoefficient p E z = 1)
    (hZ : differentialCoefficient p E' Z = 1) :
    let J := differentialCoefficient p E Z
    let Jinv := differentialCoefficient p E' z
    J * Jinv = 1 ∧ ∀ a : Γ(X, U),
      differentialCoefficient p E' a = Jinv * differentialCoefficient p E a := by
  intro J Jinv
  have he (a : Γ(X, U)) : differentialCoefficient p E' a =
      differentialCoefficient p E a * Jinv := by
    change E' ((Scheme.Hom.universalRelativeDerivation p).d a) = _
    exact (congrArg E' (differential_eq_coefficient_smul p E z hz a)).trans
      (E'.toLinearMap.map_smul _ _)
  exact ⟨(he Z).symm.trans hZ, fun a => (he a).trans (mul_comm _ _)⟩

#print axioms differentialCoefficient_restrict
#print axioms differential_parameter_change

end HartshorneC.WittCurve
