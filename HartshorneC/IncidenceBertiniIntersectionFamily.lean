module

public import HartshorneC.IncidenceBertiniIntersectionStalk

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology

namespace HartshorneC

variable {k : Type} [Field k]

theorem range_of_isPullback {X A B Z : Scheme} {a : A ⟶ X} {b : B ⟶ X}
    {s : Z ⟶ A} {t : Z ⟶ B} (h : IsPullback s t a b) :
    Set.range (s ≫ a) = Set.range a ∩ Set.range b := by
  have hr : h.isoPullback.hom ≫ (pullback.fst a b ≫ a) = s ≫ a := by
    rw [← Category.assoc, h.isoPullback_hom_fst]
  rw [← hr]
  exact ((Scheme.homeoOfIso h.isoPullback).surjective.range_comp
    (pullback.fst a b ≫ a)).trans (Scheme.Pullback.range_fst_comp a b)

theorem LineFrame.UnitMinor.disjoint_range_on_surface_of_skew {A B : LineFrame k}
    (P : A.UnitMinor) (Q : B.UnitMinor) (h : A.skew B)
    {X : Scheme} (i : X ⟶ polynomialP3 (.of k)) (a b : polynomialP1 (.of k) ⟶ X)
    (ha : a ≫ i = P.embedding) (hb : b ≫ i = Q.embedding) :
    Disjoint (Set.range a) (Set.range b) := by
  refine Set.disjoint_left.mpr fun x hxA hxB => ?_
  obtain ⟨y, rfl⟩ := hxA
  obtain ⟨z, hz⟩ := hxB
  exact Set.disjoint_left.mp (P.disjoint_range_of_skew Q h)
    ⟨y, congrArg (fun m : polynomialP1 (.of k) ⟶ polynomialP3 (.of k) => m y) ha.symm⟩
    ⟨z, (congrArg (fun m : polynomialP1 (.of k) ⟶ polynomialP3 (.of k) => m z)
      hb.symm).trans (congrArg i hz)⟩

namespace Configuration

open LineFrame

variable {p : ℕ} {ι : ZMod p →+* k} (D : Configuration ι)
  {X : Scheme} (i : X ⟶ polynomialP3 (.of k))
  (P : ∀ l : LineLabel p, (D.lineByLabel l).UnitMinor)
  (f : LineLabel p → (polynomialP1 (.of k) ⟶ X))
  (hf : ∀ l, f l ≫ i = (P l).embedding)

include D i P hf

theorem left_lines_disjoint (a b : Option (PrimePoint p)) (h : a ≠ b) :
    Disjoint (Set.range (f (.inl a))) (Set.range (f (.inl b))) :=
  (P (.inl a)).disjoint_range_on_surface_of_skew (P (.inl b)) (D.left_skew h)
    i _ _ (hf _) (hf _)

theorem right_lines_disjoint (a b : Bool ⊕ PrimeLine p) (h : a ≠ b) :
    Disjoint (Set.range (f (.inr a))) (Set.range (f (.inr b))) :=
  (P (.inr a)).disjoint_range_on_surface_of_skew (P (.inr b)) (D.right_skew h)
    i _ _ (hf _) (hf _)

theorem lines_disjoint_of_not_edge (a : Option (PrimePoint p)) (b : Bool ⊕ PrimeLine p)
    (h : ¬ edge ι a b) : Disjoint (Set.range (f (.inl a))) (Set.range (f (.inr b))) :=
  (P (.inl a)).disjoint_range_on_surface_of_skew (P (.inr b))
    (skew_of_not_crosses (D.lineByLabel_independent (.inr b))
      (h ∘ (D.crosses_iff_edge a b).mp)) i _ _ (hf _) (hf _)

/-- The marked crossings on the surface admit injectively labelled rational
points. The two line families meet exactly at those points. -/
theorem exists_node_section_family [Mono i] :
    ∃ (s t : NodeLabel ι → (Spec (.of k) ⟶ polynomialP1 (.of k))),
      (∀ n, IsPullback (s n) (t n) (f (.inl n.1.1)) (f (.inr n.1.2)) ∧
        s n ≫ f (.inl n.1.1) ≫ i ≫ projModelToSpec k 3 = 𝟙 _) ∧
      let x : NodeLabel ι → X :=
        fun n => (s n ≫ f (.inl n.1.1)) (IsLocalRing.closedPoint k)
      Function.Injective x ∧
      (⋃ a : Option (PrimePoint p), Set.range (f (.inl a))) ∩
        (⋃ b : Bool ⊕ PrimeLine p, Set.range (f (.inr b))) = Set.range x := by
  classical
  have hex (n : NodeLabel ι) := D.exists_node_isPullback n
    (P (.inl n.1.1)) (P (.inr n.1.2)) i _ _ (hf _) (hf _)
  choose s t H using hex
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  let x : NodeLabel ι → X := fun n => (s n ≫ f (.inl n.1.1)) c
  have hx (n : NodeLabel ι) :
      Set.range (f (.inl n.1.1)) ∩ Set.range (f (.inr n.1.2)) = {x n} := by
    rw [← range_of_isPullback (H n).1]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y c]
      rfl
    · rintro hz
      exact ⟨c, hz.symm⟩
  have hxmem (n : NodeLabel ι) :
      x n ∈ Set.range (f (.inl n.1.1)) ∩ Set.range (f (.inr n.1.2)) := by
    rw [hx n]
    exact Set.mem_singleton _
  refine ⟨s, t, H, ?_, ?_⟩
  · intro m n hmn
    change x m = x n at hmn
    have h₁ : m.1.1 = n.1.1 := by
      by_contra hn
      exact Set.disjoint_left.mp (D.left_lines_disjoint i P f hf _ _ hn)
        (hxmem m).1 (hmn.symm ▸ (hxmem n).1)
    have h₂ : m.1.2 = n.1.2 := by
      by_contra hn
      exact Set.disjoint_left.mp (D.right_lines_disjoint i P f hf _ _ hn)
        (hxmem m).2 (hmn.symm ▸ (hxmem n).2)
    exact Subtype.ext (Prod.ext h₁ h₂)
  · ext z
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz.1
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hz.2
      have h : edge ι a b := by
        by_contra hn
        exact Set.disjoint_left.mp (D.lines_disjoint_of_not_edge i P f hf _ _ hn) ha hb
      let n : NodeLabel ι := ⟨(a, b), h⟩
      have hz' : z ∈ Set.range (f (.inl n.1.1)) ∩ Set.range (f (.inr n.1.2)) := ⟨ha, hb⟩
      rw [hx n] at hz'
      exact ⟨n, hz'.symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨Set.mem_iUnion_of_mem n.1.1 (hxmem n).1,
        Set.mem_iUnion_of_mem n.1.2 (hxmem n).2⟩

end Configuration
end HartshorneC
