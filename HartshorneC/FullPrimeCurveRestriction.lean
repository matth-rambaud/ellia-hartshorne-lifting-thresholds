module

public import HartshorneC.FullPrimeCurveSection

/-! Simultaneous restriction to a fixed closed subscheme in all high twists. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
open Stacks.ProjectiveCohomology Stacks.Ample

namespace HartshorneC.Full

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The sections of a fixed line bundle tensored with a sufficiently high
hyperplane twist restrict surjectively to any fixed closed subscheme. -/
theorem exists_surjective_pullbackGlobalSections_positiveCartierClass
    {k : Type} [Field k] {d : ℕ} (q : grading k d) {Z : Scheme}
    (j : Z ⟶ projectiveHypersurface q) [IsClosedImmersion j]
    (M : (projectiveHypersurface q).Modules) [IsInvertibleModule (projectiveHypersurface q) M] :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n → Function.Surjective (pullbackGlobalSections j (positiveCartierClass q M n)) := by
  let S := projectiveHypersurface q
  let i := projectiveHypersurfaceι q
  let I := immersionIdeal j
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (surfaceMap q)
  have : I.IsCoherent := immersionIdeal_isCoherent j
  have hG : (idealTensor I M).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible S I M
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_curveTwist i _ hG 1 (by decide)
  refine ⟨b.toNat, ?_⟩
  intro n hn
  let L := positiveCartierClass q M n
  have : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L :=
    positiveCartierClass_isInvertible q M n
  let e : idealTensor (idealTensor I M) (curveTwist i (n : ℤ)) ≅ idealTensor I L :=
    α_ I M (curveTwist i (n : ℤ))
  exact surjective_pullbackGlobalSections_of_ext_one_idealTensor j L
    (subsingleton_ext_of_iso_target S.unitModule e 1 (hb n (by omega)))

#print axioms exists_surjective_pullbackGlobalSections_positiveCartierClass

end HartshorneC.Full
