module

public import HartshorneC.DivisorWittSquares
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial

@[expose] public noncomputable section

namespace HartshorneC.WittCurve

open scoped TensorProduct

section derivative

variable (k R : Type*) [CommRing k] [CommRing R]
variable [Algebra k R] [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R]
variable [Algebra.FormallyEtale (Polynomial k) R]

/-- The derivation on an étale parameter ring, obtained by transporting the
normalized polynomial derivative along the base-change map on differentials. -/
def etaleParameterDerivative : Derivation k R R :=
  let e := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) R).symm
  let extended := (KaehlerDifferential.polynomialEquiv k).toLinearMap.baseChange R
  let eval := TensorProduct.AlgebraTensorModule.rid (Polynomial k) R R
  ((eval.toLinearMap.comp extended).comp e.toLinearMap).compDer (KaehlerDifferential.D k R)

/-- The étale parameter has derivative one in the transported basis. -/
@[simp] theorem etaleParameterDerivative_parameter :
    etaleParameterDerivative k R ((algebraMap (Polynomial k) R) Polynomial.X) = 1 := by
  simp [etaleParameterDerivative, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- The ordinary ring-valued product rule for the transported derivation. -/
theorem etaleParameterDerivative_leibniz (x y : R) :
    etaleParameterDerivative k R (x * y) =
      etaleParameterDerivative k R x * y + x * etaleParameterDerivative k R y := by
  simpa only [smul_eq_mul, mul_comm, add_comm] using (etaleParameterDerivative k R).leibniz x y

end derivative

section fractionExtension

variable {k R K : Type*} [Field k] [CommRing R] [IsDomain R] [Field K]
variable [Algebra (Polynomial k) R] [Algebra.Etale (Polynomial k) R]
variable [Algebra R K] [IsFractionRing R K]
variable [Algebra (Polynomial k) K] [IsScalarTower (Polynomial k) R K]
variable [Algebra (RatFunc k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]

include R in
omit [IsDomain R] in
/-- A domain étale over the parameter polynomial ring has a finite separable
fraction field extension of the parameter's rational function field. -/
theorem finite_separable_fraction_of_etale :
    Algebra.IsSeparable (RatFunc k) K ∧ FiniteDimensional (RatFunc k) K := by
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale (Polynomial k) K := Algebra.FormallyEtale.comp (Polynomial k) R K
  have : Algebra.FormallyEtale (Polynomial k) (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial k))
  have : Algebra.FormallyEtale (RatFunc k) K := Algebra.FormallyEtale.of_restrictScalars (R := Polynomial k)
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  have : Algebra.EssFiniteType (Polynomial k) K := Algebra.EssFiniteType.comp (Polynomial k) R K
  have : Algebra.EssFiniteType (RatFunc k) K := Algebra.EssFiniteType.of_comp (Polynomial k) (RatFunc k) K
  have : Algebra.IsSeparable (RatFunc k) K :=
    (Algebra.FormallyEtale.iff_isSeparable (RatFunc k) K).mp inferInstance
  exact ⟨inferInstance, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

variable [Algebra k R] [IsScalarTower k (Polynomial k) R]
variable [CharP k 2] [PerfectRing k 2] [CharP R 2] [CharP K 2] [IsIntegrallyClosed R]

include K in
/-- The locally calculated primitive on an étale parameter chart. The usual
algebra towers express the two embeddings of the parameter into the
function field. -/
theorem exists_local_primitive_of_etale_parameter (f g : Fin 4 → R) (hfg : dot f g = 0)
    (hdfg : dot (dRow (etaleParameterDerivative k R).toLinearMap.toAddMonoidHom f) g = 0)
    (i j : Fin 4) (hij : i ≠ j)
    (hu : IsUnit (minor f (dRow (etaleParameterDerivative k R).toLinearMap.toAddMonoidHom f) i j)) :
    let D := (etaleParameterDerivative k R).toLinearMap.toAddMonoidHom
    let z := algebraMap (Polynomial k) R Polynomial.X
    ∃ (a b : Fin 4 → R) (ρ Az : R),
      (∀ i, f i = a i ^ 2 + z * b i ^ 2) ∧
      ComplementaryMinors f (dRow D f) g (dRow D g) ρ ∧
      quadratic f g ρ = Az ^ 2 + z * rootContraction g a b ^ 2 := by
  obtain ⟨hSep, hFin⟩ := finite_separable_fraction_of_etale (k := k) (R := R) (K := K)
  have : Algebra.IsSeparable (RatFunc k) K := hSep
  have : FiniteDimensional (RatFunc k) K := hFin
  let z := algebraMap (Polynomial k) R Polynomial.X
  have hX : algebraMap (RatFunc k) K RatFunc.X = algebraMap R K z := by
    rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) K]
    change algebraMap (Polynomial k) K Polynomial.X = _
    exact IsScalarTower.algebraMap_apply (Polynomial k) R K Polynomial.X
  exact exists_local_primitive_of_separating_parameter _ (etaleParameterDerivative_leibniz k R)
    z (etaleParameterDerivative_parameter k R) hX f g hfg hdfg i j hij hu

end fractionExtension

#print axioms etaleParameterDerivative_parameter
#print axioms finite_separable_fraction_of_etale
#print axioms exists_local_primitive_of_etale_parameter

end HartshorneC.WittCurve
