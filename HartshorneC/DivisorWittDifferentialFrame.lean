module

public import HartshorneC.DivisorWittEtaleNormal
public import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Surjective
public import Mathlib.RingTheory.RingHom.Etale

/-! The derivative of an actual relative function in the frame of an
étale parameter is the normalized algebraic parameter derivative. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.AffineDifferentials
open Stacks.AlgebraicGeometry.AffineDifferentialsIso
open scoped TensorProduct

namespace HartshorneC.WittCurve

universe u

variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
  [Algebra (Polynomial B) A] [IsScalarTower B (Polynomial B) A]
  [Algebra.FormallyEtale (Polynomial B) A]

/-- The basis of the Kähler module given by the differential of an étale
parameter. -/
def kaehlerParameterCoordinates : Ω[A⁄B] ≃ₗ[A] A :=
  ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B (Polynomial B) A).symm.trans
    (LinearEquiv.baseChange (Polynomial B) A _ _ (KaehlerDifferential.polynomialEquiv B))).trans
      (TensorProduct.AlgebraTensorModule.rid (Polynomial B) A A)

@[simp] theorem kaehlerParameterCoordinates_d (a : A) :
    kaehlerParameterCoordinates (KaehlerDifferential.D B A a) =
      etaleParameterDerivative B A a := rfl

variable {C S : Scheme.{u}} (p : C ⟶ S) (V : S.Opens) (U : C.Opens) (e : U ≤ p ⁻¹ᵁ V)

/-- The coefficient of the differential in the geometric parameter frame
is the same derivative used in the characteristic-two calculation. -/
theorem exists_affineEtaleDifferentialCoordinates
    (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (g : let : Algebra Γ(S, V) Γ(C, U) := (p.appLE V U e).hom.toAlgebra
      Polynomial Γ(S, V) →ₐ[Γ(S, V)] Γ(C, U))
    (hg : let : Algebra Γ(S, V) Γ(C, U) := (p.appLE V U e).hom.toAlgebra
      g.toRingHom.Etale) :
    ∃ E : Γ(Scheme.Hom.relativeDifferentials p, U) ≃ₗ[Γ(C, U)] Γ(C, U),
      E ((Scheme.Hom.universalRelativeDerivation p).d (g Polynomial.X)) = 1 ∧
      ∀ a : Γ(C, U),
        E ((Scheme.Hom.universalRelativeDerivation p).d a) =
          let : Algebra Γ(S, V) Γ(C, U) := (p.appLE V U e).hom.toAlgebra
          let : Algebra (Polynomial Γ(S, V)) Γ(C, U) := g.toRingHom.toAlgebra
          let : IsScalarTower Γ(S, V) (Polynomial Γ(S, V)) Γ(C, U) :=
            IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
          let : Algebra.Etale (Polynomial Γ(S, V)) Γ(C, U) := hg.toAlgebra
          etaleParameterDerivative Γ(S, V) Γ(C, U) a := by
  let : Algebra Γ(S, V) Γ(C, U) := (p.appLE V U e).hom.toAlgebra
  let : Algebra (Polynomial Γ(S, V)) Γ(C, U) := g.toRingHom.toAlgebra
  let : IsScalarTower Γ(S, V) (Polynomial Γ(S, V)) Γ(C, U) :=
    IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  let : Algebra.Etale (Polynomial Γ(S, V)) Γ(C, U) := hg.toAlgebra
  let : IsIso (kaehlerToSections p V U e) := isIso_kaehlerToSections p hU e hV
  let E := (asIso (kaehlerToSections p V U e)).toLinearEquiv.symm.trans kaehlerParameterCoordinates
  have he (a : Γ(C, U)) :
      E ((Scheme.Hom.universalRelativeDerivation p).d a) = etaleParameterDerivative Γ(S, V) Γ(C, U) a := by
    rw [← kaehlerToSections_d p V U e]
    change kaehlerParameterCoordinates
      ((asIso (kaehlerToSections p V U e)).toLinearEquiv.symm
        ((asIso (kaehlerToSections p V U e)).toLinearEquiv (CommRingCat.KaehlerDifferential.d a))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  exact ⟨E, (he _).trans (etaleParameterDerivative_parameter Γ(S, V) Γ(C, U)), he⟩

#print axioms exists_affineEtaleDifferentialCoordinates

end HartshorneC.WittCurve
