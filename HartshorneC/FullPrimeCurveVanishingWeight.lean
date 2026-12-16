module

public import HartshorneC.FullPrimeCurveWeights
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAffineNonvanishing.Basic

/-! Sections of hyperplane powers with prescribed vanishing along a closed set. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.ProjectiveCohomology Stacks.Ample

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Outside a closed set of the hypersurface, every point has a section
of a positive hyperplane twist that vanishes along the closed set and
is nonvanishing at that point. -/
theorem exists_positive_embeddedTwist_vanishing_on
    {k : Type} [Field k] {d : ℕ} (q : grading k d)
    {D : Set (projectiveHypersurface q)} (hD : IsClosed D)
    {x : projectiveHypersurface q} (hx : x ∉ D) :
    ∃ (n : ℕ) (s : Γ(embeddedTwist (projectiveHypersurfaceι q) (n : ℤ), ⊤)),
      0 < n ∧ x ∈ nonvanishingLocus (embeddedTwist (projectiveHypersurfaceι q) (n : ℤ)) s ∧
        nonvanishingLocus (embeddedTwist (projectiveHypersurfaceι q) (n : ℤ)) s ⊆ Dᶜ := by
  let S := projectiveHypersurface q
  let i := projectiveHypersurfaceι q
  let H := embeddedTwist i 1
  let W : S.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
  have hH : IsAmple S H := Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion i _
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 3)
  obtain ⟨n, hn, s, -, hxS, hSW⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite H hH
      (Set.finite_singleton x) W (Set.singleton_subset_iff.mpr hx)
  let e := embeddedTwist_tensorPowIso i n
  have hnv := Stacks.AmpleTheory.coe_powNonvanishingOpen S H n s
  refine ⟨n, e.hom.app ⊤ s, hn, ?_, ?_⟩
  · rw [nonvanishingLocus_congr e s, ← hnv]
    exact hxS (Set.mem_singleton x)
  · rw [nonvanishingLocus_congr e s, ← hnv]
    exact hSW

#print axioms exists_positive_embeddedTwist_vanishing_on

end HartshorneC.Full
