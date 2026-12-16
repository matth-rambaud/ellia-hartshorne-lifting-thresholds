module
public import HartshorneC.OddPairGeometry
public import HartshorneC.DivisorOddBertiniSeparate
public import HartshorneC.PinchCurveHighTwist

/-! Connectedness and normalization of the selected member. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini Stacks.Ample
open Stacks.Divisors Stacks.ProjectiveFromSections Stacks.VeryAmpleFixedTwist
open Stacks.SectionsVanishingOnSubscheme
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]

theorem ample_of_family (L : X.Modules) [IsInvertibleModule X L] (h : FamilyImmersion f L) :
    Scheme.Modules.IsAmple X L := by
  obtain ⟨n,s,hs,himm⟩ := h
  have hm : IsImmersion (toProjectiveSpaceOver s hs f) :=
    himm _ (toProjectiveSpaceOver_fst _ _ _) (fun j => ι_toProjectiveSpaceOver _ _ _ j)
  exact (curveFamily f s).isAmple_of_isImmersive (curveFamily_generates f hs)
    (Pi.basisFun k (Fin (n+1))) (curveFamily_immersive f hs hm _ _)

theorem normalized_member (L : X.Modules) [L.IsCoherent] [IsInvertibleModule X L]
    (B : X.IdealSheafData) (t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤))
    (v : (completeProportionalJetSystem f L B t).V)
    (hne : (completeProportionalJetSystem f L B t).sectionOf v ≠ 0)
    (havoid : Disjoint (((completeProportionalJetSystem f L B t).divisor v).support : Set X)
      (B.support : Set X)) :
    ∃ s : Γ(L, ⊤), s ≠ 0 ∧ pullbackGlobalSections B.subschemeι L s = t ∧
      AlgebraicGeometry.zeroScheme X L s = (completeProportionalJetSystem f L B t).divisor v := by
  cases isEmpty_or_nonempty B.subscheme with
  | inl he =>
    refine ⟨_,hne,?_,rfl⟩
    let M := (Scheme.Modules.pullback B.subschemeι).obj L
    apply TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩
    intro z
    exact isEmptyElim z
  | inr h =>
    obtain ⟨s,hs,he⟩ := exists_normalized_proportionalJetMember f L B t v havoid
    refine ⟨s,?_,hs,he⟩
    obtain ⟨y⟩ := h
    have hy : B.subschemeι y ∈ (B.support : Set X) := by
      rw [← B.range_subschemeι]
      exact ⟨y,rfl⟩
    have hnot : B.subschemeι y ∉ (AlgebraicGeometry.zeroScheme X L s).supportSet := by
      rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support, he]
      exact fun h => Set.disjoint_left.mp havoid h hy
    have hn : restrictionMap k f B L s ≠ 0 :=
      Stacks.Divisors.ne_zero_of_notMem_supportSet_comap L s B.subschemeι hnot
    exact fun e => hn (e ▸ map_zero _)

theorem integral_member (D : FamilyDivisors.{0,0}) [IsAlgClosed D.k] [IsProper D.toBase]
    [SmoothOfRelativeDimension 2 D.toBase] [IsIntegral D.X] (h : Scheme.Modules.IsAmple D.X D.L)
    (v : D.V) (hne : D.sectionOf v ≠ 0) (hs : Smooth ((D.divisor v).subschemeι ≫ D.toBase)) :
    IsIntegral (D.divisor v).subscheme := by
  have : Smooth D.toBase := SmoothOfRelativeDimension.smooth 2 _
  have hd : topologicalKrullDim D.X = 2 := smooth_dimension 2 D.toBase
  have := D.connectedSpace_divisor h (D.two_le_coheight_of_two_le_topologicalKrullDim hd.ge) v hne
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth ((D.divisor v).subschemeι ≫ D.toBase)

#print axioms integral_member
#print axioms normalized_member
end HartshorneC.OddSplit
