module

public import HartshorneC.PinchOddDescent
public import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.Coproduct

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.OddSplit

/-- The union of finitely many closed immersions with pairwise disjoint images
is a closed immersion from the disjoint union. -/
theorem isClosedImmersion_sigmaDesc_of_disjoint
    {I : Type} [Finite I] {Y : Scheme} {Z : I → Scheme}
    (j : ∀ a, Z a ⟶ Y) [∀ a, IsClosedImmersion (j a)]
    (hd : Pairwise fun a b => Disjoint (Set.range (j a)) (Set.range (j b))) :
    IsClosedImmersion (Sigma.desc j) := by
  let f := Sigma.desc j
  have hproper : IsProper f := Stacks.Chow.isProper_sigmaDesc_of_locallyFinite
    Z j (locallyFinite_of_finite _)
  have hstalk : SurjectiveOnStalks f := Stacks.Chow.surjectiveOnStalks_sigmaDesc Z j
  apply IsClosedImmersion.mk
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap f.continuous _ f.isClosedMap
  have hcomp (a : I) (x : Z a) : f (Sigma.ι Z a x) = j a x := by
    change (Sigma.ι Z a ≫ Sigma.desc j) x = _
    rw [Sigma.ι_comp_desc]
  intro x y heq
  obtain ⟨a, x', rfl⟩ := Stacks.Chow.exists_mem_range_sigmaι Z x
  obtain ⟨b, y', rfl⟩ := Stacks.Chow.exists_mem_range_sigmaι Z y
  rw [hcomp, hcomp] at heq
  have hab : a = b := by
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) ⟨x', rfl⟩ ⟨y', heq.symm⟩
  subst b
  rw [(j a).isClosedEmbedding.injective heq]

/-- A disjoint union on the geometric side suffices for the prime field
descent criterion, with the obstruction carried by one chosen summand. -/
theorem primeField_no_zmod_square_of_witt_summand
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    {I : Type} [Finite I] {C : Scheme} {Z : I → Scheme}
    (i : C ⟶ P3 (.of (ZMod p))) (j : ∀ a, Z a ⟶ P3 (.of k))
    (φ : ZMod p →+* k) (v : (∐ Z) ⟶ C)
    (hc : IsPullback v (Sigma.desc j) i (ambientMap (CommRingCat.ofHom φ)))
    [∀ a, IsClosedImmersion (j a)] [∀ a, Smooth (j a ≫ structureMap (.of k))]
    (hd : Pairwise fun a b => Disjoint (Set.range (j a)) (Set.range (j b))) (a : I)
    (hn : ¬ HasFlatEmbeddedLift (j a) (CommRingCat.ofHom (OddLegendre.wittReduction p k))) :
    IsClosedImmersion i ∧ Smooth (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  have hcl := isClosedImmersion_sigmaDesc_of_disjoint j hd
  have hs : Smooth (Sigma.desc j ≫ structureMap (.of k)) := by
    have hcomp : Sigma.desc j ≫ structureMap (.of k) =
        Sigma.desc (fun a => j a ≫ structureMap (.of k)) := by
      apply Sigma.hom_ext
      intro b
      simp
    rw [hcomp]
    have : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) fun _ => inferInstance
  have ha := Stacks.Chow.isClosedImmersion_sigmaι Z a
  exact primeField_no_zmod_square_of_witt_component p k i (Sigma.desc j) φ v hc
    (Sigma.ι Z a) (Sigma.ι Z a).isClosedEmbedding.isClosed_range
    (by simpa only [Sigma.ι_comp_desc] using hn)

#print axioms primeField_no_zmod_square_of_witt_summand

end HartshorneC.OddSplit
