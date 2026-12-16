module

public import HartshorneC.Direct
public import HartshorneC.DivisorCurveForBundleRecovery
public import HartshorneC.PinchCurveBaseChange

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} {k : Type} [Field k] {ι : ZMod p →+* k}

/-- Bundle recovery for the pullback of a single chosen class in each
field-extended labelled surface. -/
def FieldExtendedBundleRecovery (D : Configuration ι) (q : grading k d)
    (N : (projectiveHypersurface q).Modules) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K),
    let a := GradedRingHom.gradedAddHom (polyRed f) d q
    ∀ (g : projectiveHypersurface a ⟶ projectiveHypersurface q),
      IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed f) →
      BundleRecovery D f a ((Scheme.Modules.pullback g).obj N)

/-- Choosing one sufficiently large positive twist makes the Cartier curve
meet both the smoothness requirement and the equation restriction criterion.
The twisted class on every residue extension is the pullback of `N`. -/
theorem ArrangementSurface.hasRecoveringDivisor_of_eventualCartierCurves
    {D : Configuration ι} {q : grading k d} (S : ArrangementSurface D q)
    (N : (projectiveHypersurface q).Modules) [Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) N]
    (hrec : FieldExtendedBundleRecovery D q N)
    (hcurve : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ C : (projectiveHypersurface q).IdealSheafData,
        Nonempty C.subscheme ∧ IsEffectiveCartierDivisor C ∧
          SmoothOfRelativeDimension 1 (C.subschemeι ≫ surfaceMap q) ∧
          GeometricallyIntegral (C.subschemeι ≫ surfaceMap q) ∧
          Nonempty (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅ N)) :
    HasRecoveringDivisor D q := by
  have := S.smooth
  have := S.nonempty
  obtain ⟨b, hb⟩ := exists_finalCurve_firstStage q S.nonzero N
  obtain ⟨c, hc⟩ := hcurve
  let n := max b c
  obtain ⟨C, hCne, hC, hsm, hint, ⟨e⟩⟩ := hc n (le_max_right b c)
  let i := C.subschemeι ≫ projectiveHypersurfaceι q
  refine ⟨C.subscheme, i, hCne, inferInstance, ?_, ?_, ?_⟩
  · simpa only [i, Category.assoc] using hsm
  · simpa only [i, Category.assoc] using hint
  · intro K hK f Z i₀ v hi₀ h
    have hs := hb n (le_max_left b c) C e K f i₀ v h
    obtain ⟨g, j₀, hg, hj₀, hD₀, he₀⟩ :=
      exists_cartierClass_on_projectiveHypersurface_baseChange_field f q C hC (-(n : ℤ)) N e h
    exact ⟨hs, j₀, -(n : ℤ), (Scheme.Modules.pullback g).obj N,
      hj₀, hD₀, he₀, hrec K f g hg⟩

end HartshorneC
