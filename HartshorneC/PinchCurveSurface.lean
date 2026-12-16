module

public import HartshorneC.PinchCurveHighTwist
public import HartshorneC.PinchCurveAmbient
public import HartshorneC.PinchCurveTwist
public import HartshorneC.ArrangementSurface

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.Divisors Stacks.Bertini Stacks.ProjectiveCohomology Stacks.Ample

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a smooth marked surface, every sufficiently high hyperplane twist
of a fixed invertible module has a smooth geometrically integral Cartier
curve whose untwisted divisor sheaf is the given module. -/
theorem ArrangementSurface.eventually_exists_smooth_cartierCurve
    {p d : ℕ} {k : Type} [Field k] [IsAlgClosed k] {ι : ZMod p →+* k}
    {D : Configuration ι} {q : grading k d} (S : ArrangementSurface D q) (_hd : 0 < d)
    (N : (projectiveHypersurface q).Modules) [IsInvertibleModule (projectiveHypersurface q) N] :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ C : (projectiveHypersurface q).IdealSheafData,
        Nonempty C.subscheme ∧ IsEffectiveCartierDivisor C ∧
          SmoothOfRelativeDimension 1 (C.subschemeι ≫ surfaceMap q) ∧
          GeometricallyIntegral (C.subschemeι ≫ surfaceMap q) ∧
          Nonempty (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅ N) := by
  let i := projectiveHypersurfaceι q
  let H := embeddedTwist i 1
  have := S.smooth
  have := S.nonempty
  have := SmoothOfRelativeDimension.smooth 2 (surfaceMap q)
  have := isIntegral_smooth_projectiveHypersurface q S.nonzero
  have hH : IsAmple (projectiveHypersurface q) H :=
    Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion i _
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 3)
  obtain ⟨n₀, hn₀, hcurve⟩ := eventually_exists_smooth_curve_of_ample_twist
    (surfaceMap q) (smooth_dimension 2 (surfaceMap q)) N H hH
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  obtain ⟨C, hCne, hC, hsm, hint, ⟨e⟩⟩ := hcurve n hn
  refine ⟨C, hCne, hC, hsm, hint, ⟨?_⟩⟩
  exact twistedCartierIso_of_positive_twist i C N n
    (e ≪≫ Stacks.RelativeVeryAmple.tensorModulesMapIso _ (Iso.refl N) (embeddedTwist_tensorPowIso i n))

#print axioms ArrangementSurface.eventually_exists_smooth_cartierCurve

end HartshorneC
