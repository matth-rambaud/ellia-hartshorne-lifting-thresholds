module

public import HartshorneC.SurfaceRecovery
public import HartshorneC.PinchSurfaceFlat
public import HartshorneC.PinchSurfaceBaseChangeCharts

/-! Any equation on a special fibre with surjective restriction map lifts to
an actual flat hypersurface containing the given thickened curve. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {d : ℕ} {A K : Type} [CommRing A] [CommRing K] (red : A →+* K)
    {X Z : Scheme} (i : Z ⟶ polynomialP3 (.of K)) (j : X ⟶ polynomialP3 (.of A))
    (u : Z ⟶ X)

abbrev surfaceMap (a : grading K d) :=
  projectiveHypersurfaceι a ≫ projModelToSpec K 3

/-- Both squares are Cartesian. In particular the left-hand immersion
has the prescribed special fibre as an immersion into the surface. -/
structure PairOnSurface (a : grading K d) (b : grading A d) where
  special : Z ⟶ projectiveHypersurface a
  total : X ⟶ projectiveHypersurface b
  vertical : projectiveHypersurface a ⟶ projectiveHypersurface b
  special_eq : special ≫ projectiveHypersurfaceι a = i
  total_eq : total ≫ projectiveHypersurfaceι b = j
  special_closed : IsClosedImmersion special
  total_closed : IsClosedImmersion total
  curve_cart : IsPullback u special total vertical
  ambient_comm : vertical ≫ projectiveHypersurfaceι b = projectiveHypersurfaceι a ≫ modRed red
  surface_cart : IsPullback vertical (surfaceMap a) (surfaceMap b) (Spec.map (CommRingCat.ofHom red))

attribute [instance] PairOnSurface.special_closed PairOnSurface.total_closed

theorem pairOnSurface_of_eq [IsClosedImmersion i] [IsClosedImmersion j]
    (hc : IsPullback u i j (modRed red))
    (a : grading K d) (b : grading A d)
    (ha : (a : Poly K) ∈ idealOfClosedSubscheme (grading K) i)
    (hb : (b : Poly A) ∈ idealOfClosedSubscheme (grading A) j)
    (hab : GradedRingHom.gradedAddHom (polyRed red) d b = a) :
    Nonempty (PairOnSurface red i j u a b) := by
  obtain ⟨i', hi⟩ := exists_factor_through_projectiveHypersurface a i ha
  obtain ⟨j', hj⟩ := exists_factor_through_projectiveHypersurface b j hb
  have hp := projectiveHypersurface_pullback red b
  dsimp only at hp
  rw [hab] at hp
  obtain ⟨g, hg⟩ := hp
  have : IsClosedImmersion (i' ≫ projectiveHypersurfaceι a) := hi.symm ▸ inferInstanceAs (IsClosedImmersion i)
  have : IsClosedImmersion (j' ≫ projectiveHypersurfaceι b) := hj.symm ▸ inferInstanceAs (IsClosedImmersion j)
  refine ⟨⟨i', j', g, hi, hj, IsClosedImmersion.of_comp _ (projectiveHypersurfaceι a),
    IsClosedImmersion.of_comp _ (projectiveHypersurfaceι b), ?_,
    hg.w.symm, hg.flip.paste_vert (isPullback_projModelToSpec A K 3 red).flip⟩⟩
  have h : i' ≫ g = u ≫ j' := by
    apply (cancel_mono (projectiveHypersurfaceι b)).mp
    rw [Category.assoc, ← hg.w, ← Category.assoc, hi, Category.assoc, hj, hc.w]
  rw [← hi, ← hj] at hc
  exact (IsPullback.of_right hc.flip h hg).flip

theorem lift_pair_of_surjective_restriction
    {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* k}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {C Y : Scheme} (i₀ : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i₀]
    (j : Y ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion j]
    [Flat (j ≫ projModelToSpec (Trunc π n) 3)] (u : C ⟶ Y)
    (hc : IsPullback u i₀ j (modRed (truncRed ρ hr hn)))
    (hs : Function.Surjective (pullbackGlobalSections i₀ (twistingSheaf (grading k) (d : ℤ))))
    (a : grading k d) (hne : (a : Poly k) ≠ 0)
    (ha : (a : Poly k) ∈ idealOfClosedSubscheme (grading k) i₀) :
    ∃ b : grading (Trunc π n) d,
      GradedRingHom.gradedAddHom (polyRed (truncRed ρ hr hn)) d b = a ∧
      Flat (surfaceMap b) ∧ Nonempty (PairOnSurface (truncRed ρ hr hn) i₀ j u a b) := by
  obtain ⟨b, hb, hab⟩ := lift_homogeneous_equation_of_restriction_surjective
    π hπ.ne_zero _ hn (truncRed ρ hr hn) (truncRed_surjective hρ hr hn)
    (truncRed_ker hρ hπ hr hn) j i₀ u hc hs _ ha
  refine ⟨b, hab, flat_projectiveHypersurface_of_nonzero_reduction hπ hn hρ hr b ?_,
    pairOnSurface_of_eq _ _ _ _ hc a b ha hb hab⟩
  rwa [← hab] at hne

end HartshorneC
