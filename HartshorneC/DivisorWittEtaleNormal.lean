module

public import HartshorneC.DivisorWittEtale
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Smooth.Flat

/-! A normal affine domain étale over the parameter line has its square
decomposition without choosing a separate algebra structure on its
fraction field. -/

@[expose] public noncomputable section

open scoped nonZeroDivisors

namespace HartshorneC.WittCurve

universe u

variable {k R : Type u} [Field k] [CharP k 2] [PerfectRing k 2] [CommRing R] [IsDomain R]
  [IsIntegrallyClosed R] [Algebra k R] [Algebra (Polynomial k) R]
  [IsScalarTower k (Polynomial k) R] [Algebra.Etale (Polynomial k) R]

/-- The parameter derivative on an étale normal domain has all regular
functions as unique sums of a square and a parameter times a square. -/
theorem square_decomposition_of_etale_normal (r : R) :
    ∃ a b : R, r = a ^ 2 + algebraMap (Polynomial k) R Polynomial.X * b ^ 2 := by
  let K := FractionRing R
  let F : Polynomial k →+* K := (algebraMap R K).comp (algebraMap (Polynomial k) R)
  have hflat : Module.Flat (Polynomial k) R := inferInstance
  have hnz (x : Polynomial k) (hx : x ≠ 0) : algebraMap (Polynomial k) R x ≠ 0 := by
    intro hz
    have hr := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R)
      (mem_nonZeroDivisors_iff_ne_zero.mpr hx)
    exact one_ne_zero (hr (show x • (1 : R) = x • (0 : R) by simp [Algebra.smul_def, hz]))
  have hinj : Function.Injective (algebraMap (Polynomial k) R) := by
    intro x y he
    apply sub_eq_zero.mp
    by_contra hn
    exact hnz (x - y) hn (by rw [map_sub, he, sub_self])
  have hF : Function.Injective F := (IsFractionRing.injective R K).comp hinj
  let hF₀ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hF
  let f : RatFunc k →+* K := RatFunc.liftRingHom F hF₀
  let : Algebra (RatFunc k) K := f.toAlgebra
  have : IsScalarTower (Polynomial k) (RatFunc k) K :=
    IsScalarTower.of_algebraMap_eq fun x => (RatFunc.liftRingHom_algebraMap F hF₀ x).symm
  have : CharP R 2 := charP_of_injective_ringHom ((algebraMap k R).injective) 2
  have : CharP K 2 := charP_of_injective_ringHom (IsFractionRing.injective R K) 2
  obtain ⟨hsep, hfin⟩ := finite_separable_fraction_of_etale (k := k) (R := R) (K := K)
  let : Algebra.IsSeparable (RatFunc k) K := hsep
  let : FiniteDimensional (RatFunc k) K := hfin
  have hX : algebraMap (RatFunc k) K RatFunc.X =
      algebraMap R K (algebraMap (Polynomial k) R Polynomial.X) := RatFunc.liftRingHom_X F hF₀
  exact square_decomposition_of_separating_parameter (k := k)
    (etaleParameterDerivative k R).toLinearMap.toAddMonoidHom (etaleParameterDerivative_leibniz k R)
    _ r (etaleParameterDerivative_parameter k R) hX

#print axioms square_decomposition_of_etale_normal

end HartshorneC.WittCurve
