module

public import HartshorneC.PinchLineAlgebra
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.CoefficientAlgebra
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology
open Stacks.ProjectiveChart

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective standard open where the given coordinate is invertible. -/
abbrev coordinateOpen (R : Type) [CommRing R] (j : Fin 4) :
    (AlgebraicGeometry.Proj (grading R)).Opens :=
  Proj.basicOpen (grading R) (MvPolynomial.X j)

/-- In the affine chart presentation, constants act through the projective
structure morphism. -/
theorem coordinateOpen_coeff {R : Type} [CommRing R] (j : Fin 4) (a : R) :
    sectionsChartEquiv R j (MvPolynomial.C a) =
      ((projModelToSpec R 3).appLE ⊤ (coordinateOpen R j) le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) := by
  have h : Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R 3 =
      projModelToSpec R 3 := by
    rw [Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff, projModelToSpec_eq,
      polyDegreeZeroHom_eq_ofHom_algebraMap, Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap]
  exact (sectionsChartEquiv_C R j a).trans
    (congrArg (fun p : AlgebraicGeometry.Proj (grading R) ⟶ Spec (.of R) =>
      (p.appLE ⊤ (coordinateOpen R j) le_top).hom ((Scheme.ΓSpecIso (.of R)).inv.hom a)) h)

/-- Coordinates of a point in a standard open, normalized to one at its pivot. -/
def chartCoords {R S : Type} [CommRing R] [CommRing S]
    (j : Fin 4) (f : MvPolynomial (Fin 3) R →+* S) : Fin 4 → S :=
  fun i => f ((finSuccEquiv' j i).elim 1 MvPolynomial.X)

@[simp] theorem chartCoords_pivot {R S : Type} [CommRing R] [CommRing S]
    (j : Fin 4) (f : MvPolynomial (Fin 3) R →+* S) :
    chartCoords j f j = 1 := by
  simp [chartCoords, finSuccEquiv']

/-- Evaluation at the normalized chart coordinates agrees with evaluation
of the dehomogenized polynomial. -/
theorem eval₂_chartCoords_eq {R S : Type} [CommRing R] [CommRing S]
    (j : Fin 4) (f : MvPolynomial (Fin 3) R →+* S) (q : Poly R) :
    MvPolynomial.eval₂ (f.comp C) (chartCoords j f) q = f (dehomCoeff R j q) := by
  rw [dehomCoeff_eq_aeval, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval₂_comp_left]
  rfl

/-- A point of a standard open whose chart homomorphism factors through an
embedded closed subscheme kills every form in the projective ideal of that
subscheme, when evaluated at the normalized chart coordinates. -/
theorem eval₂_chartCoords_eq_zero_of_factors {R S : Type} [CommRing R] [CommRing S]
    {X : Scheme} (i : X ⟶ AlgebraicGeometry.Proj (grading R)) [IsClosedImmersion i]
    (j : Fin 4) (θ : Γ(AlgebraicGeometry.Proj (grading R), coordinateOpen R j) →+* S)
    (η : Γ(X, i ⁻¹ᵁ coordinateOpen R j) →+* S)
    (hθ : θ = η.comp (i.app (coordinateOpen R j)).hom)
    {d : ℕ} (q : grading R d) (hq : (q : Poly R) ∈ idealOfClosedSubscheme (grading R) i) :
    let f := θ.comp (sectionsChartEquiv R j).toRingHom
    MvPolynomial.eval₂ (f.comp C) (chartCoords j f) (q : Poly R) = 0 := by
  have hqd : (q : Poly R) ∈ grading R (d • 1) := by simp
  have hker := projectiveSpace_chartFraction_mem_ker_app R 4 i j d
    ⟨(q : Poly R), hqd⟩ hq
  have hvan := RingHom.mem_ker.mp hker
  have he := sectionsChartEquiv_dehomCoeff R j d (q : Poly R) hqd
  rw [← he] at hvan
  dsimp only
  rw [eval₂_chartCoords_eq, hθ]
  change η ((i.app (coordinateOpen R j)).hom (sectionsChartEquiv R j
    (dehomCoeff R j (q : Poly R)))) = 0
  exact (congrArg η hvan).trans η.map_zero

end HartshorneC
