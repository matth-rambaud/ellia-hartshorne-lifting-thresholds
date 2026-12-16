module

public import HartshorneC.IncidencePrimeFinalSection

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Divisors Stacks.Ample Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 1000000 in
/-- A fixed effective Cartier divisor on a smooth prime-field hypersurface
admits arbitrarily high smooth geometrically integral representatives after
adding hyperplanes. Degree-`d` sections restrict surjectively to the chosen
curve after any residue field extension. -/
theorem exists_pinch_curve_of_cartier
    {p d : ℕ} [Fact p.Prime] (q : grading (ZMod p) d)
    (hd : 0 < d) (hq : (q : Poly (ZMod p)) ≠ 0)
    [Nonempty (projectiveHypersurface q)]
    [SmoothOfRelativeDimension 2 (surfaceMap q)]
    [GeometricallyIntegral (surfaceMap q)]
    (Y : (projectiveHypersurface q).IdealSheafData) [IsEffectiveCartierDivisor Y]
    (b : ℕ) :
    ∃ (n : ℕ) (C : (projectiveHypersurface q).IdealSheafData),
      b ≤ n ∧ Nonempty C.subscheme ∧ IsEffectiveCartierDivisor C ∧
        SmoothOfRelativeDimension 1 (C.subschemeι ≫ surfaceMap q) ∧
        GeometricallyIntegral (C.subschemeι ≫ surfaceMap q) ∧
        Nonempty (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅
          invertibleSheaf Y) ∧
        ∀ (K : Type) [Field K] (η : ZMod p →+* K) {Z : Scheme}
          (i' : Z ⟶ polynomialP3 (.of K)) [IsClosedImmersion i']
          (v : Z ⟶ C.subscheme)
          (_ : IsPullback v i' (C.subschemeι ≫ projectiveHypersurfaceι q) (modRed η)),
          Function.Surjective (pullbackGlobalSections i' (twistingSheaf (grading K) (d : ℤ))) := by
  let S := projectiveHypersurface q
  let M := invertibleSheaf Y
  have : IsInvertibleModule S M := isInvertible_invertibleSheaf Y
  have : IsIntegral S := GeometricallyIntegral.isIntegral_of_subsingleton (surfaceMap q)
  obtain ⟨c, hc⟩ := Full.exists_smooth_curve_of_highCartierClass q hq M
  obtain ⟨a, ha⟩ := exists_finalCurve_firstStage q hq M
  obtain ⟨n, s, hn, hs, hzero⟩ := PrimeCurveTwist.exists_high_smooth_section p q hd hq M
    (max b (max c a))
  have := Full.positiveCartierClass_isInvertible q M n
  let C := AlgebraicGeometry.zeroScheme S (Full.positiveCartierClass q M n) s
  obtain ⟨hC, ⟨e⟩⟩ := Full.zeroScheme_positiveCartierClass M n s hs
  have : IsEffectiveCartierDivisor C := hC
  have : Smooth (C.subschemeι ≫ surfaceMap q) := hzero
  have hn' : max c a ≤ n := (le_max_right b (max c a)).trans hn
  obtain ⟨hCn, hCsm, hCi⟩ := hc n ((le_max_left c a).trans hn') C e
  exact ⟨n, C, (le_max_left b (max c a)).trans hn, hCn, hC, hCsm, hCi, ⟨e⟩,
    ha n ((le_max_right c a).trans hn') C e⟩

#print axioms exists_pinch_curve_of_cartier

end HartshorneC
