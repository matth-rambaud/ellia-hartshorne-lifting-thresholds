module

public import HartshorneC.FullPrimeCurveInterpolation
public import HartshorneC.DivisorUniformBranchRestriction

/-! Simultaneous values of sections of positive hyperplane powers. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace IsLocalRing
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.Ample

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Sections of a sufficiently high hyperplane twist realize arbitrary
scalar values relative to any stalk frames at the finite closed set. -/
theorem exists_interpolate_values_embeddedTwist
    {k : Type} [Field k] {d : ℕ} (q : grading k d)
    (T : Finset (projectiveHypersurface q)) (hT : ∀ x ∈ T, IsClosed ({x} : Set (projectiveHypersurface q))) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n →
      let S := projectiveHypersurface q
      let L := embeddedTwist (projectiveHypersurfaceι q) (n : ℤ)
      ∀ (m : ∀ x : T, L.presheaf.stalk x.val) (hm : ∀ x : T, IsStalkBasis L x.val (m x))
        (c : ∀ x : T, S.residueField x.val),
      ∃ s : Γ(L, ⊤), ∀ x : T,
        S.residue x.val ((hm x).coord ((L.presheaf.Γgerm x.val).hom s)) = c x := by
  let j := (finiteClosedPointIdeal T hT ^ (0 + 1)).subschemeι
  let S := projectiveHypersurface q
  let M := unitModule S
  let : IsInvertibleModule S M := isInvertibleModule_unit S
  obtain ⟨b, hb⟩ := exists_surjective_pullbackGlobalSections_positiveCartierClass q j M
  refine ⟨b, ?_⟩
  intro n hn S' L m hm c
  let e : positiveCartierClass q M n ≅ L := Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor S L
  have hres := surjective_pullbackGlobalSections_of_moduleIso j e.symm (hb n hn)
  choose v hv using fun x : T => S.residue_surjective x.val (c x)
  obtain ⟨s, hs⟩ := interpolate_stalkCoordinates_of_surjective_restriction L T hT 0 hres m hm v
  refine ⟨s, fun x => ?_⟩
  have h := hs x
  rw [zero_add, pow_one, ← ker_residue, RingHom.mem_ker, map_sub, sub_eq_zero] at h
  exact h.trans (hv x)

#print axioms exists_interpolate_values_embeddedTwist

end HartshorneC.Full
