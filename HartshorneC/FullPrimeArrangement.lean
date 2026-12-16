module

public import HartshorneC.FullPrimeCurve
public import HartshorneC.IncidencePrimeArrangementIdealDescent
public import HartshorneC.PinchCurveAmbient
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Assemble the prime-field construction from smooth Cartier members. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology HartshorneC.Ratios

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A nonempty smooth projective hypersurface in three-space is
geometrically integral. -/
theorem geometricallyIntegral_smooth_projectiveHypersurface {k : Type} [Field k] {d : ℕ}
    (q : grading k d) (hq : (q : Poly k) ≠ 0) [Nonempty (projectiveHypersurface q)]
    [Smooth (surfaceMap q)] : GeometricallyIntegral (surfaceMap q) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme) (IsIntegral ·) :=
    ⟨fun e h => have := h; IsIntegral.of_isIso e.hom⟩
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let f := algebraMap k K
  let a := GradedRingHom.gradedAddHom (polyRed f) d q
  obtain ⟨g, hg⟩ := projectiveHypersurface_pullback f q
  have hbase := hg.flip.paste_vert (isPullback_projModelToSpec k K 3 f).flip
  have ha : (a : Poly K) ≠ 0 :=
    ((MvPolynomial.map_injective f f.injective).ne hq).trans_eq (map_zero _)
  have : Smooth (surfaceMap a) := MorphismProperty.of_isPullback (P := @Smooth) hbase inferInstance
  have hspec : Surjective (Spec.map (CommRingCat.ofHom f)) := by
    constructor
    intro x
    exact ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) hbase.flip hspec
  obtain ⟨z, -⟩ := g.surjective (Nonempty.some (inferInstance : Nonempty (projectiveHypersurface q)))
  have : Nonempty (projectiveHypersurface a) := ⟨z⟩
  have : IsIntegral (projectiveHypersurface a) := isIntegral_smooth_projectiveHypersurface a ha
  exact IsIntegral.of_isIso hbase.isoPullback.hom

/-- The availability of arbitrarily high smooth geometrically integral
Cartier members over the prime field implies the desired finite-order
counterexample over that field. -/
theorem exists_prime_counterexample_of_cartierBertini (p : ℕ) [Fact p.Prime]
    (hcurve : ∀ {d : ℕ} (q : grading (ZMod p) d), 0 < d → (q : Poly (ZMod p)) ≠ 0 →
      ∀ [Nonempty (projectiveHypersurface q)] [SmoothOfRelativeDimension 2 (surfaceMap q)]
        [GeometricallyIntegral (surfaceMap q)]
        (M : (projectiveHypersurface q).Modules) [Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) M],
      ∀ b : ℕ, ∃ (n : ℕ) (C : (projectiveHypersurface q).IdealSheafData),
        b ≤ n ∧ Nonempty C.subscheme ∧ IsEffectiveCartierDivisor C ∧
          SmoothOfRelativeDimension 1 (C.subschemeι ≫ surfaceMap q) ∧
          GeometricallyIntegral (C.subschemeι ≫ surfaceMap q) ∧
          Nonempty (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅ M)) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      NoTwiceOrderLift p i ∧ NoCharZeroLift i := by
  obtain ⟨b, hb⟩ := (cubicConfiguration p).eventually_good
  obtain ⟨d, q, hd, hq, hsm, g, F, A, B, hg, hA, hB, hAl, hBl⟩ :=
    PrimePlane.exists_cubic_labelledSurface_with_descendedIdeals p (max b 1)
  have hdp : 0 < d := (le_max_right b 1).trans hd
  have : Nonempty (projectiveHypersurface q) := F.surface.nonempty.map g
  have : Smooth (surfaceMap q) := SmoothOfRelativeDimension.smooth 2 (surfaceMap q)
  have : GeometricallyIntegral (surfaceMap q) := geometricallyIntegral_smooth_projectiveHypersurface q hq
  let M := differenceTwist A B
  have : Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) M :=
    isInvertibleModule_differenceTwist A B hA hB
  have hbase := hg.paste_vert (isPullback_projModelToSpec _ _ 3 (PrimePlane.primeMap p)).flip
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hbase.flip
    (flat_specMap_fieldExtension (PrimePlane.primeMap p))
  let eM : (Scheme.Modules.pullback g).obj M ≅ ratioModule F.leftIdeal F.rightIdeal :=
    differenceTwist_flatPullbackIso g A B hA ≪≫ eqToIso (congrArg₂ differenceTwist hAl hBl)
  have hrec := F.fieldExtended_of_bound (by
    intro K _ η a G
    exact hb η ((le_max_left b 1).trans hd) G)
  exact exists_prime_counterexample_of_eventualCartierCurves hq hg M eM hrec
    ⟨0, fun n _ => hcurve q hdp hq M n⟩

#print axioms geometricallyIntegral_smooth_projectiveHypersurface
#print axioms exists_prime_counterexample_of_cartierBertini

end HartshorneC.Full
