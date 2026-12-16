module

public import HartshorneC.PinchGeoCut
public import HartshorneC.ProjectiveModel
public import HartshorneC.SmoothDimension
public import StacksFrontier.Topology.Dimension.ClosedSubsetDimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedSubschemeProjQuotient.Saturation
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.HomogeneousIdealSheaf

@[expose] public noncomputable section

open Set Order TopologicalSpace Topology AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open IrreducibleCloseds (closureSingleton)
open Stacks.ProjectiveCohomology
open Stacks.ClosedSubschemeProjQuotient

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Chains in projective three-space have length at most three. -/
theorem pinchChainBound_projectiveSpace (k : Type) [Field k] :
    PinchChainBound (Set.univ : Set (ProjectiveSpectrum (grading k))) 4 := by
  intro x hx t ht
  have hd : topologicalKrullDim (ProjectiveSpectrum (grading k)) = 3 :=
    Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 4) (by decide)
  have hl := LTSeries.length_le_krullDim t
  change (t.length : WithBot ℕ∞) ≤ topologicalKrullDim (ProjectiveSpectrum (grading k)) at hl
  rw [hd] at hl
  have h : t.length ≤ 3 := by exact_mod_cast hl
  omega

/-- Chains whose last member is the closure of a point on a smooth closed
space curve have length at most one. -/
theorem pinchChainBound_smoothCurve_range
    {k : Type} [Field k] {Y : Scheme} [Nonempty Y]
    (i : Y ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3)] :
    PinchChainBound (Set.range i) 2 := by
  intro x hx t ht
  let S := Set.range i
  have hc : IsClosed S := i.isClosedEmbedding.isClosed_range
  have hS (j : Fin (t.length + 1)) : (t j : Set (polynomialP3 (.of k))) ⊆ S := by
    refine (SetLike.coe_subset_coe.mpr (t.monotone (Fin.le_last j))).trans ?_
    change (t.last : Set _) ⊆ S
    rw [ht]
    exact closure_minimal (singleton_subset_iff.mpr hx) hc
  let F (j : Fin (t.length + 1)) : IrreducibleCloseds S :=
    ⟨Subtype.val ⁻¹' (t j : Set (polynomialP3 (.of k))),
      isIrreducible_preimage_subtypeVal (t j).isIrreducible (hS j),
      (t j).isClosed.preimage continuous_subtypeVal⟩
  have hF : StrictMono F := by
    intro a b hab
    refine lt_of_le_of_ne (preimage_mono (SetLike.coe_subset_coe.mpr (t.strictMono hab).le)) ?_
    intro he
    apply (t.strictMono hab).ne
    apply SetLike.coe_injective
    have himage := congrArg (fun T : IrreducibleCloseds S => Subtype.val '' (T : Set S)) he
    simpa [F, image_preimage_eq_inter_range, Subtype.range_coe_subtype,
      inter_eq_self_of_subset_left (hS a), inter_eq_self_of_subset_left (hS b)] using himage
  let tS : LTSeries (IrreducibleCloseds S) := LTSeries.mk t.length F hF
  have hl : (t.length : WithBot ℕ∞) ≤ topologicalKrullDim S :=
    LTSeries.length_le_krullDim tS
  have hd : topologicalKrullDim Y = 1 := smooth_dimension 1 (i ≫ projModelToSpec k 3)
  have he : topologicalKrullDim Y = topologicalKrullDim S :=
    i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
  rw [← he, hd] at hl
  have h : t.length ≤ 1 := by exact_mod_cast hl
  omega

/-- The projective primes containing the homogeneous ideal of a closed
subscheme are points of that subscheme. -/
theorem mem_range_of_idealOfClosedSubscheme_le
    {k : Type} [Field k] {Y : Scheme} (i : Y ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    (x : ProjectiveSpectrum (grading k))
    (hx : idealOfClosedSubscheme (grading k) i ≤ x.asHomogeneousIdeal.toIdeal) :
    x ∈ Set.range i := by
  let I := homogeneousIdealOfClosedSubscheme (grading k) i
  let q := Stacks.RingTheory.HomogeneousQuotient.quotientMk (grading k) I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have he : ambientHom (grading k) i = Proj.map q (Proj.irrelevant_le_map_of_surjective q hq) :=
    Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop_eq_map _ _ q _
      (mapDomain_eq_top (grading k) i)
  have hmem : x ∈ Set.range (ambientHom (grading k) i) := by
    rw [he]
    let J := x.asHomogeneousIdeal
    have hk : RingHom.ker (q : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 4) k ⧸ I.toIdeal) ≤ J.toIdeal :=
      fun a ha => hx (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    have hcomap : (J.toIdeal.map q).comap q = J.toIdeal := by
      refine (Ideal.comap_map_of_surjective q hq _).trans ?_
      rw [← RingHom.ker_eq_comap_bot]
      exact sup_eq_left.mpr hk
    have : J.toIdeal.IsPrime := x.isPrime
    have hp : (J.toIdeal.map q).IsPrime := Ideal.map_isPrime_of_surjective hq hk
    let B := Stacks.RingTheory.HomogeneousQuotient.quotientGrading (grading k) I
    have hirr : (HomogeneousIdeal.irrelevant (grading k)).toIdeal ≤
        (HomogeneousIdeal.irrelevant B).toIdeal.comap q :=
      (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun d hd a ha =>
        HomogeneousIdeal.mem_irrelevant_of_mem _ hd (GradedRingHom.map_mem q ha)
    let z : ProjectiveSpectrum B :=
      { asHomogeneousIdeal := J.map q
        isPrime := hp
        not_irrelevant_le := fun hle => x.not_irrelevant_le fun a ha => by
          have h : a ∈ (J.toIdeal.map q).comap q := Ideal.comap_mono hle (hirr ha)
          rwa [hcomap] at h }
    exact ⟨z, ProjectiveSpectrum.ext (HomogeneousIdeal.ext hcomap)⟩
  obtain ⟨z, hz⟩ := hmem
  have : CompactSpace (AlgebraicGeometry.Proj (grading k)) :=
    compactSpace_of_adjoin_degreeOne_eq_top _
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k)
  let e := projQuotientIso (grading k) i
  refine ⟨e.inv z, ?_⟩
  have hcomp : e.inv ≫ i = ambientHom (grading k) i := by
    exact (congrArg (fun f => e.inv ≫ f)
      (projQuotientIso_hom_comp_ambientHom (grading k) i).symm).trans
        (Iso.inv_hom_id_assoc e (ambientHom (grading k) i))
  exact (congrArg (fun f => f z) hcomp).trans hz

end HartshorneC
