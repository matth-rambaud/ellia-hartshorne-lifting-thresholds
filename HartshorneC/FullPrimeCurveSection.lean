module

public import HartshorneC.FullPrimeCurveConnected
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral

/-! From a smooth section to the prime-field finite-order counterexample. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.Ample

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The positive presentation of the required Cartier class. -/
abbrev positiveCartierClass {k : Type} [Field k] {d : ℕ} (q : grading k d)
    (M : (projectiveHypersurface q).Modules) (n : ℕ) : (projectiveHypersurface q).Modules :=
  Stacks.RelativeVeryAmple.tensorModules _ M (embeddedTwist (projectiveHypersurfaceι q) n)

instance positiveCartierClass_isInvertible {k : Type} [Field k] {d : ℕ} (q : grading k d)
    (M : (projectiveHypersurface q).Modules) [IsInvertibleModule (projectiveHypersurface q) M] (n : ℕ) :
    SheafOfModules.IsInvertible (projectiveHypersurface q).sheaf.obj
      (projectiveHypersurface q).ringCatSheaf.property (positiveCartierClass q M n) := by
  let S := projectiveHypersurface q
  let H := embeddedTwist (projectiveHypersurfaceι q) (n : ℤ)
  have hM : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property M :=
    ‹IsInvertibleModule S M›
  have hH : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property H :=
    embeddedTwist_isInvertible (projectiveHypersurfaceι q) (n : ℤ)
  have : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hM
  have : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hH
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    (Stacks.SheafOfModules.isInvertible_tensorSheaf S.presheaf S.ringCatSheaf.property M H)

set_option maxHeartbeats 600000 in
/-- A nonzero section of the positive class defines an effective Cartier
divisor of the prescribed class. -/
theorem zeroScheme_positiveCartierClass {k : Type} [Field k] {d : ℕ} {q : grading k d}
    [IsIntegral (projectiveHypersurface q)] (M : (projectiveHypersurface q).Modules)
    [IsInvertibleModule (projectiveHypersurface q) M] (n : ℕ)
    (s : Γ(positiveCartierClass q M n, ⊤)) (hs : s ≠ 0) :
    let C := AlgebraicGeometry.zeroScheme (projectiveHypersurface q) (positiveCartierClass q M n) s
    IsEffectiveCartierDivisor C ∧
      Nonempty (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅ M) := by
  let S := projectiveHypersurface q
  let L := positiveCartierClass q M n
  have : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L :=
    positiveCartierClass_isInvertible q M n
  let t := Stacks.SheafOfModules.sectionsOfTop L s
  have ht : t.eval (op ⊤) = s := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  have hreg := isRegularSection_of_eval_top_ne_zero L t (ne_of_eq_of_ne ht hs)
  let C := AlgebraicGeometry.zeroScheme S L (t.eval (op ⊤))
  have hC : IsEffectiveCartierDivisor C := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S L t).mpr hreg
  let e : invertibleSheaf' C ≅ L := (invertibleSheafIsoZeroSchemeOfIsRegularSection L t hreg).symm
  have he := twistedCartierIso_of_positive_twist (projectiveHypersurfaceι q) C M (n : ℤ) e
  change (fun u => IsEffectiveCartierDivisor (AlgebraicGeometry.zeroScheme S L u) ∧
    Nonempty (twistedCartierSheaf (projectiveHypersurfaceι q)
      (AlgebraicGeometry.zeroScheme S L u) (-(n : ℤ)) ≅ M)) s
  rw [← ht]
  exact ⟨hC, ⟨he⟩⟩

/-- A nonzero section with smooth zero scheme in arbitrarily high degree
is enough to obtain the prime-field counterexample. -/
theorem exists_prime_counterexample_of_smooth_section (p : ℕ) [Fact p.Prime]
    (hsection : ∀ {d : ℕ} (q : grading (ZMod p) d), 0 < d → (q : Poly (ZMod p)) ≠ 0 →
      ∀ [Nonempty (projectiveHypersurface q)] [SmoothOfRelativeDimension 2 (surfaceMap q)]
        [GeometricallyIntegral (surfaceMap q)]
        (M : (projectiveHypersurface q).Modules) [IsInvertibleModule (projectiveHypersurface q) M],
      ∀ b : ℕ, ∃ (n : ℕ) (s : Γ(positiveCartierClass q M n, ⊤)),
        b ≤ n ∧ s ≠ 0 ∧ Smooth ((AlgebraicGeometry.zeroScheme (projectiveHypersurface q)
          (positiveCartierClass q M n) s).subschemeι ≫ surfaceMap q)) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      NoTwiceOrderLift p i ∧ NoCharZeroLift i := by
  apply exists_prime_counterexample_of_cartierBertini p
  intro d q hd hq hne hsm hgeom M hM b
  obtain ⟨c, hc⟩ := exists_smooth_curve_of_highCartierClass q hq M
  obtain ⟨n, s, hn, hs, hzero⟩ := hsection q hd hq M (max b c)
  let C := AlgebraicGeometry.zeroScheme (projectiveHypersurface q) (positiveCartierClass q M n) s
  have : IsIntegral (projectiveHypersurface q) := GeometricallyIntegral.isIntegral_of_subsingleton (surfaceMap q)
  obtain ⟨hC, ⟨e⟩⟩ := zeroScheme_positiveCartierClass M n s hs
  have : IsEffectiveCartierDivisor C := hC
  have : Smooth (C.subschemeι ≫ surfaceMap q) := hzero
  obtain ⟨hCn, hCsm, hCi⟩ := hc n ((le_max_right b c).trans hn) C e
  exact ⟨n, C, (le_max_left b c).trans hn, hCn, hC, hCsm, hCi, ⟨e⟩⟩

#print axioms zeroScheme_positiveCartierClass
#print axioms exists_prime_counterexample_of_smooth_section

end HartshorneC.Full
