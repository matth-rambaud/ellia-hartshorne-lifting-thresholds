module

public import HartshorneC.BundleRecovery
public import HartshorneC.Specialization

/-! The two inputs left on the direct route are a high-twist smooth
divisor and separate recovery of the branches from its twisted class. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} {k : Type} [Field k] {ι : ZMod p →+* k} (D : Configuration ι)
    (q : grading k d)

/-- A smooth curve over the chosen field with the required Cartier
specialization and recovery data after every further residue extension. -/
def HasRecoveringDivisor : Prop :=
  ∃ (C : Scheme) (i : C ⟶ polynomialP3 (.of k)),
    Nonempty C ∧ IsClosedImmersion i ∧
    SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3) ∧
    GeometricallyIntegral (i ≫ projModelToSpec k 3) ∧
    ∀ (K : Type) [Field K] (f : k →+* K) (Z : Scheme)
      (i₀ : Z ⟶ polynomialP3 (.of K)) (v : Z ⟶ C) [IsClosedImmersion i₀],
      IsPullback v i₀ i (modRed f) →
      CartierCurveData D f (GradedRingHom.gradedAddHom (polyRed f) d q) i₀

theorem badCurve_of_recoveringDivisor (hp : p.Prime) [CharP k p]
    (hne : (q : Poly k) ≠ 0) (h : HasRecoveringDivisor D q) : HasBadCurve k := by
  obtain ⟨C, i, hC, hi, hs, hg, hr⟩ := h
  have hc := recoversLines_of_cartierCurveData D i q hne hr
  refine ⟨C, i ≫ (projectiveModelIso (.of k)).inv, hC, inferInstance, ?_, ?_,
    hc.noCharZeroLift hp⟩
  · rw [Category.assoc, projectiveModelIso_inv_structure]
    exact hs
  · rw [Category.assoc, projectiveModelIso_inv_structure]
    exact hg

/-- The surface can be taken over the algebraic closure of a purely
transcendental extension. A further extension for choosing the curve
is harmless. The bound is allowed to depend on the arrangement. -/
theorem conjectureC_of_recoveringDivisors
    (construct : ∀ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      let k := AlgebraicClosure (ZMod p)
      ∀ D : Configuration (ZMod.castHom (dvd_refl p) k),
      ∃ N : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] (f : k →+* K) (d : ℕ) (_ : N ≤ d)
        (q : grading K d), ArrangementSurface (D.baseExtend f) q →
        ∃ (T : Type) (_ : Field T) (g : K →+* T),
          HasRecoveringDivisor ((D.baseExtend f).baseExtend g)
            (GradedRingHom.gradedAddHom (polyRed g) d q)) :
    ConjectureC := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨D⟩ := exists_configuration (k := k) (p := p)
  obtain ⟨N, hN⟩ := construct p hp D
  let d := N + Fintype.card (Configuration.LineLabel p)
  obtain ⟨m, q, hs⟩ := D.exists_arrangement_surface d (by unfold d; omega)
  let K := GenericCoefficientField k (Fin m)
  let f := algebraMap k K
  obtain ⟨T, _, g, h⟩ := hN K f _ (by unfold d; omega) q hs
  have hT : CharP T p := charP_of_injective_ringHom (g.comp f).injective p
  refine ⟨T, inferInstance, hT, badCurve_of_recoveringDivisor _ _ hp ?_ h⟩
  exact ((MvPolynomial.map_injective g g.injective).ne hs.nonzero).trans_eq (map_zero _)

end HartshorneC
