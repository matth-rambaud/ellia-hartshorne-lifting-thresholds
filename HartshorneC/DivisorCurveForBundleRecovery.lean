module

public import HartshorneC.DivisorCurveFirstStage
public import HartshorneC.DivisorCurveFieldExtension
public import HartshorneC.PinchCurveTwist
public import HartshorneC.SmoothDimension

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf negativeTwist differenceTwist)
open Stacks.Ample (unitModule)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveCohomology (projModelToSpec)

namespace HartshorneC

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The residual class of two effective Cartier divisors is invertible. -/
theorem curveDifferenceTwist_isInvertible {S : Scheme.{u}} (A B : S.IdealSheafData)
    [IsEffectiveCartierDivisor A] [IsEffectiveCartierDivisor B] :
    SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property (differenceTwist A B) := by
  let F : S.Modules := invertibleSheaf A
  let G : S.Modules := negativeTwist B
  let : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property F :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
      (Stacks.Divisors.isInvertible_invertibleSheaf A)
  let : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property G :=
    Stacks.Divisors.stacksIsInvertible_negativeTwist B
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    (Stacks.SheafOfModules.isInvertible_tensorSheaf S.presheaf S.ringCatSheaf.property F G)

/-- Tensoring back by the positive hyperplane degree recovers the
positive presentation of the associated sheaf of the Cartier curve. -/
def positiveCartierIso_of_twistedCartierIso {k : Type} [CommRing k] {S : Scheme}
    (i : S ⟶ polynomialP3 (.of k)) (D : S.IdealSheafData) (M : S.Modules) (m : ℤ)
    (e : twistedCartierSheaf i D (-m) ≅ M) :
    invertibleSheaf D ≅ idealTensor M (embeddedTwist i m) := by
  let T := embeddedTwist i
  let L : S.Modules := invertibleSheaf D
  let cancel : Stacks.RelativeVeryAmple.tensorModules S (T (-m)) (T m) ≅ unitModule S :=
    embeddedTwist_addIso i (-m) m ≪≫ eqToIso (congrArg T (neg_add_cancel m)) ≪≫
      embeddedTwist_zeroIso i
  exact (Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor S L).symm ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso S (Iso.refl L) cancel.symm ≪≫
    (Stacks.TensorSheafSpellingIso.tensorModulesAssociator S L (T (-m)) (T m)).symm ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso S e (Iso.refl (T m))

/-- A sufficiently positive Cartier curve of class `nH + M` in the
smooth degree-`d` surface gives surjective restriction of degree-`d`
sections after every field extension. -/
theorem exists_finalCurve_firstStage
    {k : Type} [Field k] {d : ℕ} (q : grading k d) (hq : (q : Poly k) ≠ 0)
    [Nonempty (projectiveHypersurface q)]
    [SmoothOfRelativeDimension 2 (surfaceMap q)]
    (M : (projectiveHypersurface q).Modules) [Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) M] :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (D : (projectiveHypersurface q).IdealSheafData)
      [IsEffectiveCartierDivisor D],
      (twistedCartierSheaf (projectiveHypersurfaceι q) D (-(n : ℤ)) ≅ M) →
      ∀ (K : Type) [Field K] (η : k →+* K) {Z : Scheme}
        (i' : Z ⟶ polynomialP3 (.of K)) [IsClosedImmersion i']
        (v : Z ⟶ D.subscheme) (_ : IsPullback v i' (D.subschemeι ≫ projectiveHypersurfaceι q) (modRed η)),
        Function.Surjective (pullbackGlobalSections i' (twistingSheaf (grading K) (d : ℤ))) := by
  let S := projectiveHypersurface q
  let i := projectiveHypersurfaceι q
  let p := surfaceMap q
  let : ∀ X : Scheme, HasExt.{0} X.Modules :=
    fun X => have := Scheme.Modules.hasDerivedCategory X; hasExt_of_hasDerivedCategory X.Modules
  let : HasExt.{0} (polynomialP3 (.of k)).Modules := ‹∀ X : Scheme, HasExt.{0} X.Modules› _
  let : HasExt.{0} S.Modules := ‹∀ X : Scheme, HasExt.{0} X.Modules› _
  have : Smooth p := SmoothOfRelativeDimension.smooth 2 p
  have hCM : IsCohenMacaulay S := smooth_over_field_CM p
  have hequi : TopologicalSpace.Equidimensional S := smooth_equidimensional 2 p
  have hdim : topologicalKrullDim S = 2 := by simpa using smooth_dimension 2 p
  obtain ⟨n₀, hn₀⟩ := @exists_curve_firstStage_restriction_of_form k _ d q hq _ _ hCM hequi hdim M
    (inferInstanceAs (Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) M))
  refine ⟨n₀, ?_⟩
  intro n hn D hD e K hK η Z i' hi' v cart
  have hpos := positiveCartierIso_of_twistedCartierIso i D M (n : ℤ) e
  obtain ⟨-, hv, -⟩ := @hn₀ n hn D hD hpos
  let : HasExt.{0} (polynomialP3 (.of K)).Modules := ‹∀ X : Scheme, HasExt.{0} X.Modules› _
  exact (curve_firstStage_restriction_fieldExtension η 3 cart (d : ℤ) hv).2

end HartshorneC
