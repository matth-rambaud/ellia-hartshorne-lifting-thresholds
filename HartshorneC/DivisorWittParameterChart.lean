module

public import HartshorneC.DivisorWittCharts
public import HartshorneC.DivisorWittFrameTransition
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! On an affine parameter chart, the characteristic-two square
decomposition and the geometric frame use the same local parameter. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace HartshorneC.WittCurve

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) {U : C.Opens}

abbrev specFieldEquiv :
    Γ(Spec (.of k), ⊤) ≃+* k :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv

/-- Transport the polynomial parameter from ordinary (k)-algebras to the
structure map on sections of (operatorname{Spec} k). -/
def geometricEtaleParameter
    (g : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      Polynomial k →ₐ[k] Γ(C, U)) :
    let : Algebra Γ(Spec (.of k), ⊤) Γ(C, U) := (p.appLE ⊤ U le_top).hom.toAlgebra
    Polynomial Γ(Spec (.of k), ⊤) →ₐ[Γ(Spec (.of k), ⊤)] Γ(C, U) := by
  let : Algebra k Γ(C, U) := parameterChartAlgebra p U
  let : Algebra Γ(Spec (.of k), ⊤) Γ(C, U) := (p.appLE ⊤ U le_top).hom.toAlgebra
  let e := specFieldEquiv (k := k)
  refine { toRingHom := g.toRingHom.comp (Polynomial.mapEquiv e).toRingHom
           commutes' := fun b => ?_ }
  change g (Polynomial.map e.toRingHom (Polynomial.C b)) = (p.appLE ⊤ U le_top).hom b
  rw [Polynomial.map_C]
  refine (g.commutes (e b)).trans ?_
  change (p.appLE ⊤ U le_top).hom (e.symm (e b)) = (p.appLE ⊤ U le_top).hom b
  rw [e.symm_apply_apply]

private theorem geometricEtaleParameter_isEtale
    (g : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      Polynomial k →ₐ[k] Γ(C, U))
    (hg : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      g.Etale) :
    let : Algebra Γ(Spec (.of k), ⊤) Γ(C, U) := (p.appLE ⊤ U le_top).hom.toAlgebra
    (geometricEtaleParameter p g).Etale := by
  let : Algebra k Γ(C, U) := parameterChartAlgebra p U
  let : Algebra Γ(Spec (.of k), ⊤) Γ(C, U) := (p.appLE ⊤ U le_top).hom.toAlgebra
  exact (RingHom.Etale.respectsIso.cancel_left_isIso
    (Polynomial.mapEquiv (specFieldEquiv (k := k))).toCommRingCatIso.hom
    (CommRingCat.ofHom g.toRingHom)).mpr hg

/-- One and the same affine parameter gives the actual differential frame
and a square decomposition of every regular function on a normal integral
chart in characteristic two. -/
theorem exists_parameter_frame_and_squares [CharP k 2] [PerfectRing k 2]
    [IsDomain Γ(C, U)] [IsIntegrallyClosed Γ(C, U)] (hU : IsAffineOpen U)
    (g : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      Polynomial k →ₐ[k] Γ(C, U))
    (hg : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      g.Etale) :
    ∃ (z : Γ(C, U)) (E : Γ(Scheme.Hom.relativeDifferentials p, U) ≃ₗ[Γ(C, U)] Γ(C, U)),
      differentialCoefficient p E z = 1 ∧
      ∀ a : Γ(C, U), ∃ x y : Γ(C, U), a = x ^ 2 + z * y ^ 2 := by
  let : Algebra k Γ(C, U) := parameterChartAlgebra p U
  let : Algebra (Polynomial k) Γ(C, U) := g.toRingHom.toAlgebra
  let : IsScalarTower k (Polynomial k) Γ(C, U) :=
    IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  let : Algebra.Etale (Polynomial k) Γ(C, U) := hg.toAlgebra
  let f := geometricEtaleParameter p g
  have hf := geometricEtaleParameter_isEtale p g hg
  have hparam : f Polynomial.X = g Polynomial.X := by
    change g (Polynomial.map (specFieldEquiv (k := k)).toRingHom Polynomial.X) = _
    rw [Polynomial.map_X]
  obtain ⟨E, hE, -⟩ := exists_affineEtaleDifferentialCoordinates p ⊤ U
    le_top (isAffineOpen_top _) hU f hf
  refine ⟨g Polynomial.X, E, ?_, ?_⟩
  · rw [← hparam]
    exact hE
  · exact square_decomposition_of_etale_normal (k := k)

#print axioms exists_parameter_frame_and_squares

end HartshorneC.WittCurve
