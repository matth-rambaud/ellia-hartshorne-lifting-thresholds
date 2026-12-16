module

public import HartshorneC.FullPrimeBundle
public import HartshorneC.FullCubicRestriction
public import HartshorneC.PrimePlaneExtensionTrunc
public import HartshorneC.PrimeThreshold
public import HartshorneC.DivisorCurveForBundleRecovery
public import HartshorneC.PinchCurveBaseChange

/-! Lift obstruction for a prime-field curve in the descended Cartier class. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} [Fact p.Prime]

/-- A sufficiently positive twist of a class with full-arrangement recovery
obstructs a flat embedded lift at length `2e+1` in every residue extension. -/
theorem noTwiceOrderLift_of_highCartierClass
    {q : grading (ZMod p) d} (hq : (q : Poly (ZMod p)) ≠ 0)
    [Nonempty (projectiveHypersurface q)] [SmoothOfRelativeDimension 2 (surfaceMap q)]
    {g₀ : projectiveHypersurface (cubicEquation q) ⟶ projectiveHypersurface q}
    (hg₀ : IsPullback g₀ (projectiveHypersurfaceι (cubicEquation q)) (projectiveHypersurfaceι q)
      (modRed (PrimePlane.primeMap p)))
    (M : (projectiveHypersurface q).Modules) [Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) M]
    {N : (projectiveHypersurface (cubicEquation q)).Modules}
    (eM : (Scheme.Modules.pullback g₀).obj M ≅ N)
    (hrec : FieldExtendedBundleRecovery (cubicConfiguration p) (cubicEquation q) N) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n → ∀ C : (projectiveHypersurface q).IdealSheafData,
      ∀ [IsEffectiveCartierDivisor C],
      (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅ M) →
      NoTwiceOrderLift p ((C.subschemeι ≫ projectiveHypersurfaceι q) ≫
        (projectiveModelIso (.of (ZMod p))).inv) := by
  obtain ⟨b, hb⟩ := exists_finalCurve_firstStage q hq M
  refine ⟨b, ?_⟩
  intro n hn C hC eC
  apply PrimePlane.NoTwiceOrderLiftOverCubic.implies_noTwiceOrderLift
  intro K _ f η R _ _ _ _ red hs π e hi he hπ hpe hLift
  let i := C.subschemeι ≫ projectiveHypersurfaceι q
  let I := i ≫ (projectiveModelIso (.of (ZMod p))).inv
  let f' := CommRingCat.ofHom f
  let A := CommRingCat.of (Trunc π (2*e+1))
  let hn' := Nat.succ_pos (2*e)
  let s := CommRingCat.ofHom (truncRed red hπ hn')
  let i₀ := extended I f' ≫ (projectiveModelIso (.of K)).hom
  let v := pullback.fst I (ambientMap f')
  have h₀ : IsPullback v i₀ i (modRed f) := by
    have hc := polynomial_cartesian (IsPullback.of_hasPullback I (ambientMap f'))
    simpa only [v, i₀, extended, I, f', CommRingCat.hom_ofHom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] using hc
  have : IsClosedImmersion i₀ := by unfold i₀ extended I i; infer_instance
  have hres := hb n hn C eC K f i₀ v h₀
  let a := GradedRingHom.gradedAddHom (polyRed f) d q
  obtain ⟨g, j₀, hg, hj₀, hD₀, ⟨e₀⟩⟩ :=
    exists_cartierClass_on_projectiveHypersurface_baseChange_field f q C hC (-(n : ℤ)) M eC h₀
  have hrec' := bundleRecovery_after_cubic_baseChange hg₀ eM hrec f η hg
  have ha : (a : Poly K) ∈ idealOfClosedSubscheme (grading K) i₀ :=
    (mem_projectiveIdeal_iff_restriction_eq_zero i₀ a).mpr
      ((evalForm_eq_zero_iff_factors_through_hypersurface a i₀).mpr ⟨j₀, hj₀⟩)
  obtain ⟨X, j, u, hj, hjflat, hcart⟩ := hLift
  let j' := j ≫ (projectiveModelIso A).hom
  have : IsClosedImmersion j' := by unfold j'; infer_instance
  have : Flat (j' ≫ projModelToSpec A 3) := by
    dsimp only [j']
    rw [Category.assoc, projectiveModelIso_hom_structure]
    exact hjflat
  have hc : IsPullback u i₀ j' (modRed (truncRed red hπ hn')) :=
    polynomial_cartesian (f := s) hcart
  obtain ⟨b, hb', hba⟩ := lift_homogeneous_equation_of_restriction_surjective
    π hi.ne_zero _ hn' (truncRed red hπ hn') (truncRed_surjective hs hπ hn')
    (truncRed_ker hs hi hπ hn') j' i₀ u hc hres _ ha
  have hne' : (a : Poly K) ≠ 0 :=
    ((MvPolynomial.map_injective f f.injective).ne hq).trans_eq (map_zero _)
  have : Flat (surfaceMap b) := flat_projectiveHypersurface_of_nonzero_reduction hi hn' hs hπ b (by
    change (GradedRingHom.gradedAddHom (polyRed (truncRed red hπ hn')) d b : Poly K) ≠ 0
    rw [hba]
    exact hne')
  obtain ⟨P⟩ := pairOnSurface_of_eq _ _ _ _ hc a b ha hb' hba
  have eq : j₀ = P.special := (cancel_mono (projectiveHypersurfaceι a)).mp
    (hj₀.trans P.special_eq.symm)
  subst j₀
  obtain ⟨L, hL, hL₀⟩ := P.exists_invertible_lift_of_twistedCartierIso hi hn' hs hπ hD₀
    (-(n : ℤ)) ((Scheme.Modules.pullback g).obj M) e₀
  obtain ⟨G⟩ := hrec' R red hs π e hi he hπ b P.vertical P.surface_cart P.ambient_comm L hL hL₀
  have hz : (p : Trunc π (e + 1)) = 0 :=
    (PrimePlane.markedConfiguration PrimePlane.cubicBasis).markedLines_force_characteristic
      η hs hi hπ _ (G.restrictToMarked PrimePlane.cubicBasis)
  exact Nat.not_succ_le_self e ((trunc_char_iff hi hpe (e + 1)).mp hz)

/-- Eventual smooth geometrically integral members of the descended class
produce a counterexample over the prime field with the finite-order bound. -/
theorem exists_prime_counterexample_of_eventualCartierCurves
    {q : grading (ZMod p) d} (hq : (q : Poly (ZMod p)) ≠ 0)
    [Nonempty (projectiveHypersurface q)] [SmoothOfRelativeDimension 2 (surfaceMap q)]
    {g₀ : projectiveHypersurface (cubicEquation q) ⟶ projectiveHypersurface q}
    (hg₀ : IsPullback g₀ (projectiveHypersurfaceι (cubicEquation q)) (projectiveHypersurfaceι q)
      (modRed (PrimePlane.primeMap p)))
    (M : (projectiveHypersurface q).Modules) [Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) M]
    {N : (projectiveHypersurface (cubicEquation q)).Modules}
    (eM : (Scheme.Modules.pullback g₀).obj M ≅ N)
    (hrec : FieldExtendedBundleRecovery (cubicConfiguration p) (cubicEquation q) N)
    (hcurve : ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      ∃ (n : ℕ) (C : (projectiveHypersurface q).IdealSheafData),
        b ≤ n ∧ Nonempty C.subscheme ∧ IsEffectiveCartierDivisor C ∧
          SmoothOfRelativeDimension 1 (C.subschemeι ≫ surfaceMap q) ∧
          GeometricallyIntegral (C.subschemeι ≫ surfaceMap q) ∧
          Nonempty (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅ M)) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      NoTwiceOrderLift p i ∧ NoCharZeroLift i := by
  obtain ⟨b, hb⟩ := noTwiceOrderLift_of_highCartierClass hq hg₀ M eM hrec
  obtain ⟨n₀, hn₀⟩ := hcurve
  obtain ⟨n, C, hn, hCne, hC, hsm, hint, ⟨e⟩⟩ := hn₀ (max b n₀) (le_max_right _ _)
  let i := (C.subschemeι ≫ projectiveHypersurfaceι q) ≫ (projectiveModelIso (.of (ZMod p))).inv
  have hfin : NoTwiceOrderLift p i := hb n ((le_max_left _ _).trans hn) C e
  refine ⟨C.subscheme, i, hCne, inferInstance, ?_, ?_, hfin, hfin.noCharZeroLift (Fact.out)⟩
  · dsimp only [i]
    rw [Category.assoc, projectiveModelIso_inv_structure]
    simpa only [Category.assoc] using hsm
  · dsimp only [i]
    rw [Category.assoc, projectiveModelIso_inv_structure]
    simpa only [Category.assoc] using hint

#print axioms noTwiceOrderLift_of_highCartierClass
#print axioms exists_prime_counterexample_of_eventualCartierCurves

end HartshorneC.Full
