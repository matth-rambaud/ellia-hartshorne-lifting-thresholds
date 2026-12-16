module

public import HartshorneC.PolynomialLift

/-! Reduction from lifting a space curve to lifting a hypersurface and the
curve on it over a single truncated valuation ring. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} {k : Type} [Field k] {C : Scheme}
    {ι : ZMod p →+* k} (D : Configuration ι) (i : C ⟶ polynomialP3 (.of k))

/-- The projective hypersurface on the residue field is specified by its
degree and equation.  The implication from a lifted pair may use the
entire equation on the thickening. -/
def SurfaceRecovery (a : grading k d) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K)
    (Z : Scheme) (i₀ : Z ⟶ polynomialP3 (.of K)) (v : Z ⟶ C) [IsClosedImmersion i₀],
    IsPullback v i₀ i (projModelMap 3 f) →
    Function.Surjective (pullbackGlobalSections i₀ (twistingSheaf (grading K) (d : ℤ))) ∧
    (GradedRingHom.gradedAddHom (polyRed f) d a : Poly K) ∈
      idealOfClosedSubscheme (grading K) i₀ ∧
    ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
      (red : R →+* K), Function.Surjective red →
      ∀ (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ (hπ : red π = 0)
      (X : Scheme) (j : X ⟶ polynomialP3 (.of (Trunc π (2*e+1)))) (u : Z ⟶ X)
      [IsClosedImmersion j] [Flat (j ≫ projModelToSpec (Trunc π (2*e+1)) 3)],
      IsPullback u i₀ j (modRed (truncRed red hπ (Nat.succ_pos (2*e)))) →
      ∀ b : grading (Trunc π (2*e+1)) d,
        (b : Poly (Trunc π (2*e+1))) ∈ idealOfClosedSubscheme (grading (Trunc π (2*e+1))) j →
        GradedRingHom.gradedAddHom (polyRed (truncRed red hπ (Nat.succ_pos (2*e)))) d b =
          GradedRingHom.gradedAddHom (polyRed f) d a →
        Nonempty (D.MarkedLines f (truncRed red hπ (Nat.succ_pos e)))

theorem SurfaceRecovery.recoversLines {D : Configuration ι} {i : C ⟶ polynomialP3 (.of k)}
    {a : grading k d} (h : SurfaceRecovery D i a) : RecoversLines i D := by
  intro K _ f R _ _ _ _ red hs π e hi he hπ Z X i₀ j v u _ _ _ h₀ hc
  obtain ⟨hres, ha, hrec⟩ := h K f Z i₀ v h₀
  let hn := Nat.succ_pos (2*e)
  obtain ⟨b, hb, hba⟩ := lift_homogeneous_equation_of_restriction_surjective
    π hi.ne_zero _ hn (truncRed red hπ hn) (truncRed_surjective hs hπ hn)
    (truncRed_ker hs hi hπ hn) j i₀ u hc hres _ ha
  exact hrec R red hs π e hi he hπ X j u hc b hb hba

/-- It suffices to construct the surface and curve for a single fixed
configuration in each algebraic closure, with the indicated recovery property. -/
theorem conjectureC_of_surfaceRecovery
    (h : ∀ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      let k := AlgebraicClosure (ZMod p)
      ∀ D : Configuration (ZMod.castHom (dvd_refl p) k),
      ∃ (d : ℕ) (a : grading k d) (C : Scheme) (i : C ⟶ polynomialP3 (.of k)),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3) ∧
      GeometricallyIntegral (i ≫ projModelToSpec k 3) ∧ SurfaceRecovery D i a) :
    ConjectureC := by
  apply conjectureC_of_gridCurves
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨D⟩ := exists_configuration (k := k) (p := p)
  obtain ⟨_, _, C, i, hC, hi, hs, hg, hr⟩ := h p hp D
  exact ⟨k, inferInstance, inferInstance, C, i, hC, hi, hs, hg, _, D, hr.recoversLines⟩

end HartshorneC
