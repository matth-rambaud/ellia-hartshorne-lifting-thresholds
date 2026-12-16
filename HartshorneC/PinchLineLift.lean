module

public import HartshorneC.PinchLineProjective
public import HartshorneC.PinchTwistLift

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology

namespace HartshorneC.LineFrame.UnitMinor

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The embedded line is a morphism over the coefficient spectrum. -/
@[reassoc]
theorem embedding_structure {R : Type} [CommRing R] {L : LineFrame R} (P : L.UnitMinor) :
    P.embedding ≫ projModelToSpec R 3 = projModelToSpec R 1 := by
  have h : polyDegreeZeroHom R 3 ≫ CommRingCat.ofHom L.lineGradedMap.gradedZeroRingHom =
      polyDegreeZeroHom R 1 := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => Subtype.ext ?_)
    exact L.lineGradedMap_C a
  rw [embedding, projModelToSpec_eq, projModelToSpec_eq, ← Category.assoc,
    AlgebraicGeometry.Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp, h]

/-- Both independent coordinate equations of the special-fibre line lift
to degree-one equations of a flat embedded lift over a principal
truncation. Their coefficients reduce to the explicit nonpivot forms. -/
theorem exists_lifted_equations
    {R k : Type} [CommRing R] [IsDomain R] [Field k]
    {L : LineFrame k} (P : L.UnitMinor)
    (π : R) (hπ : π ≠ 0) (n : ℕ) (hn : 0 < n)
    (red : Trunc π n →+* k) (hred : Function.Surjective red)
    (hker : RingHom.ker red = Ideal.span {truncMap π n π})
    {X : Scheme} (i : X ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion i]
    [Flat (i ≫ projModelToSpec (Trunc π n) 3)]
    (u : polynomialP1 (.of k) ⟶ X) (hcart : IsPullback u P.embedding i (modRed red)) :
    ∃ (ℓ m : Fin 4) (q₁ q₂ : grading (Trunc π n) 1),
      ℓ ≠ P.i ∧ ℓ ≠ P.j ∧ m ≠ P.i ∧ m ≠ P.j ∧ ℓ ≠ m ∧
        (q₁ : Poly (Trunc π n)) ∈ idealOfClosedSubscheme (grading (Trunc π n)) i ∧
        (q₂ : Poly (Trunc π n)) ∈ idealOfClosedSubscheme (grading (Trunc π n)) i ∧
        GradedRingHom.gradedAddHom (polyRed red) 1 q₁ = P.equation ℓ ∧
        GradedRingHom.gradedAddHom (polyRed red) 1 q₂ = P.equation m := by
  obtain ⟨ℓ, m, hℓi, hℓj, hmi, hmj, hℓm⟩ := P.exists_nonpivot_pair
  have lift (v : Fin 4) := lift_homogeneous_equation_of_restriction_surjective
    π hπ n hn red hred hker i P.embedding u hcart (P.restriction_surjective 1)
    (P.equation v) (P.equation_mem_projectiveIdeal v)
  obtain ⟨q₁, h₁, hr₁⟩ := lift ℓ
  obtain ⟨q₂, h₂, hr₂⟩ := lift m
  exact ⟨ℓ, m, q₁, q₂, hℓi, hℓj, hmi, hmj, hℓm, h₁, h₂, hr₁, hr₂⟩

#print axioms exists_lifted_equations

end HartshorneC.LineFrame.UnitMinor
