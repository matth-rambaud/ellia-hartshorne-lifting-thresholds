module

public import HartshorneC.PinchLineIntersectionFlat
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
public import StacksFrontier.AlgebraicGeometry.LocallyPrincipalPullback.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

/-- An open-and-closed subscheme of an effective Cartier divisor is also
an effective Cartier divisor in the ambient scheme. -/
theorem cartier_of_clopen_component {Q Y S : Scheme} (q : Q ⟶ Y) [IsOpenImmersion q]
    [IsClosedImmersion q] (j : Y ⟶ S) [IsClosedImmersion j]
    (hJ : IsEffectiveCartierDivisor j.ker) : IsEffectiveCartierDivisor (q ≫ j).ker := by
  let U : S.Opens := ⟨(j '' (Set.range q)ᶜ)ᶜ,
    (j.isClosedEmbedding.isClosedMap _ q.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩
  have hpre : Set.preimage j (Set.range U.ι) = Set.range q := by
    rw [Scheme.Opens.range_ι]
    change Set.preimage j (j '' (Set.range q)ᶜ)ᶜ = _
    rw [Set.preimage_compl, Set.preimage_image_eq _ j.isClosedEmbedding.injective, compl_compl]
  have hsub : Set.range (q ≫ j) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    exact show q x ∈ Set.preimage j (Set.range U.ι) from hpre.symm ▸ Set.mem_range_self x
  let a := IsOpenImmersion.lift U.ι (q ≫ j) hsub
  have ha : a ≫ U.ι = q ≫ j := IsOpenImmersion.lift_fac _ _ _
  have hcart : IsPullback a q U.ι j := IsOpenImmersion.isPullback _ _ _ _ ha.symm (Opens.ext hpre)
  have hcart' : IsPullback a (𝟙 Q) U.ι (q ≫ j) := by
    refine IsOpenImmersion.isPullback _ _ _ _ (by simpa only [Category.id_comp] using ha.symm) ?_
    rw [Scheme.Hom.opensRange_of_isIso (𝟙 Q : Q ⟶ Q)]
    exact Opens.ext (Set.eq_univ_of_forall fun x => hsub (Set.mem_range_self x))
  have hJK : (q ≫ j).ker.comap U.ι = j.ker.comap U.ι := by
    rw [← cartier_ker_eq_comap hcart', cartier_ker_eq_comap hcart]
  have hCartierU : IsEffectiveCartierDivisor ((q ≫ j).ker.comap U.ι) := by
    rw [hJK]
    exact isPullbackDefined_of_flat U.ι _ hJ
  apply isEffectiveCartierDivisor_of_forall_mem_support
  intro x hx
  have hsupp : x ∈ Set.range (q ≫ j) := by
    change x ∈ ((q ≫ j).ker.support : Set S) at hx
    rwa [Scheme.Hom.support_ker, (q ≫ j).isClosedEmbedding.isClosed_range.closure_eq] at hx
  obtain ⟨z, rfl⟩ := hsub hsupp
  obtain ⟨V, hV, hz, f, hf, he⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ hCartierU z
  let e := (U.ι.appIso V).symm.commRingCatIsoToRingEquiv
  refine ⟨⟨U.ι ''ᵁ V, hV.image_of_isOpenImmersion U.ι⟩, e f, ⟨z, hz, rfl⟩, ?_, ?_⟩
  · have hcomap := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (q ≫ j).ker U.ι ⟨V, hV⟩
    change ((q ≫ j).ker.comap U.ι).ideal ⟨V, hV⟩ =
      (((q ≫ j).ker).ideal ⟨U.ι ''ᵁ V, hV.image_of_isOpenImmersion U.ι⟩).comap e.toRingHom at hcomap
    rw [← Ideal.map_comap_of_surjective e.toRingHom e.surjective
      ((q ≫ j).ker.ideal ⟨U.ι ''ᵁ V, hV.image_of_isOpenImmersion U.ι⟩), ← hcomap, he,
      Ideal.map_span, Set.image_singleton]
    rfl
  · exact isRegular_iff_mem_nonZeroDivisors.mp (isRegular_ringEquiv e hf)

#print axioms cartier_of_clopen_component

end HartshorneC
