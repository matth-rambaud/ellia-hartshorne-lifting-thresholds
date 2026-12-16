module

public import HartshorneC.OddPairSeparation
public import HartshorneC.IncidenceOddProjectionPairs

/-! Simultaneous smoothness, ramification avoidance and point separation
from a dimension estimate for the locus of identified pairs. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini
open Stacks.Ample CategoryTheory.Limits
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem smooth_embedded_member_of_separation (D : FamilyDivisors.{0,0}) [IsAlgClosed D.k]
    [SmoothOfRelativeDimension 2 D.toBase] [IsProper D.toBase]
    [NoetherianSpace D.universalDivisorScheme]
    [LocallyOfFinitePresentation D.universalFamilyMap]
    (hgen : D.Generates) (x : D.X)
    (Z : Set D.X) (hz : Z.Finite) (hzc : ∀ z ∈ Z, IsClosed ({z} : Set D.X))
    (hr : 3 ≤ Nat.card D.basisIndex)
    (hjet : ∀ z : D.X, IsClosed ({z} : Set D.X) → z ∉ Z → Function.Surjective (D.evalVector z))
    (F : D.X ⟶ P3 (.of D.k)) (hF : F ≫ structureMap (.of D.k) = D.toBase)
    (hbranch : SheafOfModules.supp (Limits.cokernel
      (projectionDifferential F (structureMap (.of D.k)))) ⊆ Z)
    [IsFinite F] [IsInvertibleModule D.X D.L]
    (hdim : topologicalKrullDim (projectionPairOpen F).toScheme ≤ 1)
    (hsep : ∀ y z : D.X, IsClosed ({y} : Set D.X) → y ≠ z → z ∉ Z →
      ∃ v : D.V, y ∉ nonvanishingLocus D.L (D.sectionOf v) ∧
        z ∈ nonvanishingLocus D.L (D.sectionOf v)) :
    ∃ c : Fin (Module.finrank D.k D.V) → D.k,
      let I := D.divisor (∑ i, c i • D.basis i)
      D.sectionOf (∑ i, c i • D.basis i) ≠ 0 ∧ Smooth (I.subschemeι ≫ D.toBase) ∧
        Disjoint (I.support : Set D.X) Z ∧ IsClosedImmersion (I.subschemeι ≫ F) := by
  let A := projectionPairOpen F
  have hc : IsClosed Z := by
    have := hz.isClosed_biUnion (f := fun z => {z}) hzc
    rwa [Set.biUnion_of_singleton] at this
  let V : D.X.Opens := ⟨Zᶜ, hc.isOpen_compl⟩
  let W : A.toScheme.Opens := projectionPairFst F ⁻¹ᵁ V ⊓ projectionPairSnd F ⁻¹ᵁ V
  let j := W.ι ≫ A.ι
  let u := j ≫ pullback.fst F F
  let v := j ≫ pullback.snd F F
  have huv : v ≫ D.toBase = u ≫ D.toBase := by
    unfold v; rw [← hF, Category.assoc, ← pullback.condition_assoc]
    simp [u]
  have : LocallyOfFiniteType u := by unfold u j; infer_instance
  have : LocallyOfFiniteType v := by unfold v j; infer_instance
  have : IsLocallyNoetherian D.X := LocallyOfFiniteType.isLocallyNoetherian D.toBase
  have : CompactSpace D.X := QuasiCompact.compactSpace_of_compactSpace D.toBase
  have : NoetherianSpace (pullback F F : Scheme) := by
    let h : (pullback F F : Scheme) ⟶ D.X := pullback.fst F F
    have : IsLocallyNoetherian (pullback F F : Scheme) := LocallyOfFiniteType.isLocallyNoetherian h
    have : CompactSpace (pullback F F : Scheme) := QuasiCompact.compactSpace_of_compactSpace h
    have : IsNoetherian (pullback F F : Scheme) := ⟨⟩
    infer_instance
  have : NoetherianSpace A.toScheme := Topology.IsEmbedding.subtypeVal.noetherianSpace
  have : NoetherianSpace W.toScheme := Topology.IsEmbedding.subtypeVal.noetherianSpace
  have : JacobsonSpace D.X := LocallyOfFiniteType.jacobsonSpace D.toBase
  refine smooth_embedded_member_of_pair_space D hgen x Z hz hzc hr hjet F hF hbranch
    (u ≫ D.toBase) u v rfl huv (W.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim) ?_ ?_
  · intro t ht
    have hu : IsClosed ({u t} : Set D.X) := u.closedPoints_subset_preimage_closedPoints ht
    have hv : IsClosed ({v t} : Set D.X) := v.closedPoints_subset_preimage_closedPoints ht
    have hne : u t ≠ v t := by
      intro he
      let a := pointOfClosedPoint (u ≫ D.toBase) t ht
      have ha : a ≫ u = a ≫ v := by
        apply ext_of_apply_closedPoint_eq D.toBase
        · rw [Category.assoc]; exact pointOfClosedPoint_comp _ _ _
        · rw [Category.assoc, huv]; exact pointOfClosedPoint_comp _ _ _
        · simpa [a] using he
      have hb : (a ≫ u) ≫ pullback.diagonal F = a ≫ j := by
        apply pullback.hom_ext
        · simp [u]
        · rw [Category.assoc, pullback.diagonal_snd, ha]; simp [v]
      apply (W.ι t).property
      refine ⟨(a ≫ u) (IsLocalRing.closedPoint D.k), ?_⟩
      rw [← Scheme.Hom.comp_apply, hb, Scheme.Hom.comp_apply]
      simp [a,j]
    exact rank_of_separation D _ _ hu hv (hsep _ _ hu hne t.property.2)
      (hsep _ _ hv hne.symm t.property.1)
  · intro y z _ _ hy hz' hne he
    obtain ⟨t,ht,ht'⟩ := exists_projectionPair_of_ne_of_eq F hne he
    exact ⟨⟨t, show projectionPairFst F t ∈ V ∧ projectionPairSnd F t ∈ V from
      ⟨ht.symm ▸ (show y ∈ V from hy), ht'.symm ▸ (show z ∈ V from hz')⟩⟩,ht,ht'⟩

#print axioms smooth_embedded_member_of_separation
end HartshorneC.OddSplit
