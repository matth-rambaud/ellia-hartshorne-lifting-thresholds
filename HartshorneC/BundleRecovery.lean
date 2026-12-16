module

public import HartshorneC.PinchSurfaceCartierTwist
public import HartshorneC.PinchSurfaceBaseChange
public import HartshorneC.ArrangementSurface

/-! Isolate the two-divisor argument from the choice and the lifting of
the curve. No thickening of a curve occurs in the recovery hypothesis. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} {k K : Type} [Field k] [Field K] {ι : ZMod p →+* k}
    (D : Configuration ι) (f : k →+* K) (a : grading K d)

/-- The target for two-divisor recovery. Only a flat hypersurface and an
invertible sheaf on it are supplied over the longer truncation. -/
def BundleRecovery (L₀ : (projectiveHypersurface a).Modules) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
      (red : R →+* K), Function.Surjective red →
      ∀ (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ (hπ : red π = 0)
      (b : grading (Trunc π (2*e+1)) d) [Flat (surfaceMap b)]
      (g : projectiveHypersurface a ⟶ projectiveHypersurface b),
      IsPullback g (surfaceMap a) (surfaceMap b)
        (Spec.map (CommRingCat.ofHom (truncRed red hπ (Nat.succ_pos (2*e))))) →
      g ≫ projectiveHypersurfaceι b =
        projectiveHypersurfaceι a ≫ modRed (truncRed red hπ (Nat.succ_pos (2*e))) →
      ∀ L : (projectiveHypersurface b).Modules,
      SheafOfModules.IsInvertible (projectiveHypersurface b).presheaf
        (projectiveHypersurface b).ringCatSheaf.property L →
      Nonempty ((Scheme.Modules.pullback g).obj L ≅ L₀) →
      Nonempty (D.MarkedLines f (truncRed red hπ (Nat.succ_pos e)))

/-- A special-fibre Cartier curve whose twisted divisor class is the
one used in the recovery argument. -/
def CartierCurveData {Z : Scheme} (i₀ : Z ⟶ polynomialP3 (.of K)) : Prop :=
  Function.Surjective (pullbackGlobalSections i₀ (twistingSheaf (grading K) (d : ℤ))) ∧
  ∃ (j₀ : Z ⟶ projectiveHypersurface a) (m : ℤ)
    (L₀ : (projectiveHypersurface a).Modules),
    j₀ ≫ projectiveHypersurfaceι a = i₀ ∧ IsEffectiveCartierDivisor j₀.ker ∧
    Nonempty (twistedCartierSheaf (projectiveHypersurfaceι a) j₀.ker m ≅ L₀) ∧
    BundleRecovery D f a L₀

theorem recoversLines_of_cartierCurveData {C : Scheme} (i : C ⟶ polynomialP3 (.of k))
    (q : grading k d) (hne : (q : Poly k) ≠ 0)
    (h : ∀ (K : Type) [Field K] (f : k →+* K) (Z : Scheme)
      (i₀ : Z ⟶ polynomialP3 (.of K)) (v : Z ⟶ C) [IsClosedImmersion i₀],
      IsPullback v i₀ i (modRed f) →
      CartierCurveData D f (GradedRingHom.gradedAddHom (polyRed f) d q) i₀) :
    RecoversLines i D := by
  apply SurfaceRecovery.recoversLines (a := q)
  intro K _ f Z i₀ v _ h₀
  let a := GradedRingHom.gradedAddHom (polyRed f) d q
  obtain ⟨hs, j₀, m, L₀, hj₀, hD, ⟨e₀⟩, hrec⟩ := h K f Z i₀ v h₀
  have ha : (a : Poly K) ∈ idealOfClosedSubscheme (grading K) i₀ :=
    (mem_projectiveIdeal_iff_restriction_eq_zero i₀ a).mpr
      ((evalForm_eq_zero_iff_factors_through_hypersurface a i₀).mpr ⟨j₀, hj₀⟩)
  refine ⟨hs, ha, ?_⟩
  intro R _ _ _ _ red hred π e hi he hπ X j u _ _ hc b hb hba
  let hn := Nat.succ_pos (2*e)
  have hne' : (a : Poly K) ≠ 0 :=
    (MvPolynomial.map_injective f f.injective).ne hne |>.trans_eq (map_zero _)
  have : Flat (surfaceMap b) := flat_projectiveHypersurface_of_nonzero_reduction
    hi hn hred hπ b (by change (GradedRingHom.gradedAddHom (polyRed (truncRed red hπ hn)) d b : Poly K) ≠ 0
                        rw [hba]; exact hne')
  obtain ⟨P⟩ := pairOnSurface_of_eq _ _ _ _ hc a b ha hb hba
  have eq : j₀ = P.special := (cancel_mono (projectiveHypersurfaceι a)).mp
    (hj₀.trans P.special_eq.symm)
  subst j₀
  obtain ⟨L, hL, hL₀⟩ := P.exists_invertible_lift_of_twistedCartierIso hi hn hred hπ hD m L₀ e₀
  exact hrec R red hred π e hi he hπ b P.vertical P.surface_cart P.ambient_comm L hL hL₀

end HartshorneC
