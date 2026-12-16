module

public import HartshorneC.PinchOddDescentShearCoordinates
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.DimensionOfProjectiveSpace

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpaceOfModule
open Stacks.AlgebraicGeometry.ProjTwistChain

namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false

/-- A projective curve missing the centre induces a finite projection.
This uses affineness of the ambient projection, so no additional
nonconstancy test on the curve is needed. -/
theorem exists_finite_projection_off_center {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Nontrivial V] {C : Scheme}
    (i : C ⟶ projectiveSpaceOfModule k V) [IsClosedImmersion i]
    (W : Submodule k V) (h : Disjoint (Set.range i) (linearSubspace k V W)) :
    ∃ (j : C ⟶ (projectionDomain k V W).toScheme),
      j ≫ (projectionDomain k V W).ι = i ∧ IsFinite (j ≫ projection k V W) := by
  have hsub : Set.range i ⊆ Set.range (projectionDomain k V W).ι := by
    rw [Scheme.Opens.range_ι, coe_mapDomain_subtype]
    exact Set.subset_compl_iff_disjoint_right.mpr h
  let j := IsOpenImmersion.lift (projectionDomain k V W).ι i hsub
  have hj : j ≫ (projectionDomain k V W).ι = i := IsOpenImmersion.lift_fac _ _ _
  exact ⟨j, hj, isFinite_projection_of_isClosedImmersion i W j hj⟩

private theorem dim_le_of_finite {X Y : Scheme} (f : X ⟶ Y) [IsFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y :=
  Topology.topologicalKrullDim_le_of_continuous_of_specializes_injective f.base f.continuous
    fun _ _ h he => eq_of_specializes_of_base_eq_of_isIntegralHom f h he

/-- The coordinate ring of the pair scheme over any affine chart of a
projective line is finite type and at most one-dimensional. -/
theorem projectionPair_chart_ring {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (hV : Module.finrank k V = 2)
    {C T : Scheme} (f : C ⟶ projectiveSpaceOfModule k V)
    (g : T ⟶ projectiveSpaceOfModule k V) [IsFinite f] [IsFinite g]
    (U : (projectiveSpaceOfModule k V).affineOpens) :
    let P := pullback (f ∣_ U.val) (g ∣_ U.val)
    let w := pullback.fst (f ∣_ U.val) (g ∣_ U.val) ≫ (f ∣_ U.val) ≫
      U.val.ι ≫ projectiveSpaceOfModuleToSpec k V
    let a : Algebra k Γ(P, ⊤) :=
      (((Scheme.ΓSpecIso (.of k)).inv ≫ w.appTop).hom).toAlgebra
    @Algebra.FiniteType k Γ(P, ⊤) _ _ a ∧ ringKrullDim Γ(P, ⊤) ≤ 1 := by
  let P := pullback (f ∣_ U.val) (g ∣_ U.val)
  let q : P ⟶ U.val.toScheme := pullback.fst _ _ ≫ (f ∣_ U.val)
  have hq : IsFinite q := inferInstanceAs (IsFinite (pullback.fst _ _ ≫ (f ∣_ U.val)))
  have : IsAffine U.val.toScheme := U.property
  have : IsAffine P := isAffine_of_isAffineHom q
  let w := q ≫ U.val.ι ≫ projectiveSpaceOfModuleToSpec k V
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have hw : LocallyOfFiniteType w := inferInstanceAs (LocallyOfFiniteType
    (q ≫ U.val.ι ≫ projectiveSpaceOfModuleToSpec k V))
  have hap := HasRingHomProperty.appTop (P := @LocallyOfFiniteType) w hw
  have htop : RingHom.FiniteType (((Scheme.ΓSpecIso (.of k)).inv ≫ w.appTop).hom) := by
    exact RingHom.FiniteType.comp hap (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  have hdimU : topologicalKrullDim U.val.toScheme ≤ 1 := by
    refine U.val.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans ?_
    exact (topologicalKrullDim_projectiveSpaceOfModule_of_finrank_eq
      (n := 1) hV).le
  have hdimP := (dim_le_of_finite q).trans hdimU
  have hdimΓ : topologicalKrullDim P = ringKrullDim Γ(P, ⊤) :=
    (IsHomeomorph.topologicalKrullDim_eq _ P.isoSpec.hom.homeomorph.isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  exact ⟨htop, hdimΓ ▸ hdimP⟩

#print axioms exists_finite_projection_off_center
#print axioms projectionPair_chart_ring

end HartshorneC.OddGrid
