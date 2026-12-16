module

public import HartshorneC.FullConfiguration
public import HartshorneC.IncidenceBertiniIntersectionFamily
public import HartshorneC.IncidenceCartier

/-! A smooth surface containing an arbitrary finite two-family arrangement. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k]

namespace Configuration

open LineFrame

variable {σ : Shape} (D : Configuration σ k)
  {X : Scheme} (i : X ⟶ polynomialP3 (.of k))
  (P : ∀ l : σ.LineLabel, (D.lineByLabel l).UnitMinor)
  (f : σ.LineLabel → (polynomialP1 (.of k) ⟶ X))
  (hf : ∀ l, f l ≫ i = (P l).embedding)

include D i P hf

theorem left_lines_disjoint (a b : σ.Left) (h : a ≠ b) :
    Disjoint (Set.range (f (.inl a))) (Set.range (f (.inl b))) :=
  (P (.inl a)).disjoint_range_on_surface_of_skew (P (.inl b)) (D.left_skew h)
    i _ _ (hf _) (hf _)

theorem right_lines_disjoint (a b : σ.Right) (h : a ≠ b) :
    Disjoint (Set.range (f (.inr a))) (Set.range (f (.inr b))) :=
  (P (.inr a)).disjoint_range_on_surface_of_skew (P (.inr b)) (D.right_skew h)
    i _ _ (hf _) (hf _)

theorem lines_disjoint_of_not_edge (a : σ.Left) (b : σ.Right)
    (h : ¬ σ.edge a b) : Disjoint (Set.range (f (.inl a))) (Set.range (f (.inr b))) :=
  (P (.inl a)).disjoint_range_on_surface_of_skew (P (.inr b))
    (skew_of_not_crosses (D.lineByLabel_independent (.inr b))
      (h ∘ (D.crosses_iff_edge a b).mp)) i _ _ (hf _) (hf _)

/-- The marked crossings on the surface admit injectively labelled rational
points. The two line families meet exactly at those points. -/
theorem exists_node_section_family [Mono i] :
    ∃ (s t : σ.NodeLabel → (Spec (.of k) ⟶ polynomialP1 (.of k))),
      (∀ n, IsPullback (s n) (t n) (f (.inl n.1.1)) (f (.inr n.1.2)) ∧
        s n ≫ f (.inl n.1.1) ≫ i ≫ projModelToSpec k 3 = 𝟙 _) ∧
      let x : σ.NodeLabel → X :=
        fun n => (s n ≫ f (.inl n.1.1)) (IsLocalRing.closedPoint k)
      Function.Injective x ∧
      (⋃ a : σ.Left, Set.range (f (.inl a))) ∩
        (⋃ b : σ.Right, Set.range (f (.inr b))) = Set.range x := by
  classical
  have hex (n : σ.NodeLabel) := D.exists_node_isPullback n
    (P (.inl n.1.1)) (P (.inr n.1.2)) i _ _ (hf _) (hf _)
  choose s t H using hex
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  let x : σ.NodeLabel → X := fun n => (s n ≫ f (.inl n.1.1)) c
  have hx (n : σ.NodeLabel) :
      Set.range (f (.inl n.1.1)) ∩ Set.range (f (.inr n.1.2)) = {x n} := by
    rw [← range_of_isPullback (H n).1]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y c]
      rfl
    · rintro hz
      exact ⟨c, hz.symm⟩
  have hxmem (n : σ.NodeLabel) :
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
      have h : σ.edge a b := by
        by_contra hn
        exact Set.disjoint_left.mp (D.lines_disjoint_of_not_edge i P f hf _ _ hn) ha hb
      let n : σ.NodeLabel := ⟨(a, b), h⟩
      have hz' : z ∈ Set.range (f (.inl n.1.1)) ∩ Set.range (f (.inr n.1.2)) := ⟨ha, hb⟩
      rw [hx n] at hz'
      exact ⟨n, hz'.symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨Set.mem_iUnion_of_mem n.1.1 (hxmem n).1,
        Set.mem_iUnion_of_mem n.1.2 (hxmem n).2⟩

end Configuration

variable {σ : Shape} {d : ℕ} (D : Configuration σ k) (q : grading k d)

/-- The line embeddings factor through a nonempty smooth hypersurface. -/
structure ArrangementSurface : Prop where
  nonzero : (q : Poly k) ≠ 0
  nonempty : Nonempty (projectiveHypersurface q)
  smooth : SmoothOfRelativeDimension 2 (surfaceMap q)
  contains : ∀ a (P : (D.lineByLabel a).UnitMinor),
    ∃ j : polynomialP1 (.of k) ⟶ projectiveHypersurface q,
      IsClosedImmersion j ∧ j ≫ projectiveHypersurfaceι q = P.embedding

/-- All labels refer to the same copies of the projective line and
the points on them in all three assertions on intersections. -/
structure LabelledSurface where
  surface : ArrangementSurface D q
  line : σ.LineLabel → (polynomialP1 (.of k) ⟶ projectiveHypersurface q)
  closed : ∀ l, IsClosedImmersion (line l)
  hom : ∀ l, line l ≫ projectiveHypersurfaceι q = (D.pivot l).embedding
  leftDisjoint : Pairwise (fun i j => Disjoint (Set.range (line (.inl i))) (Set.range (line (.inl j))))
  rightDisjoint : Pairwise (fun i j => Disjoint (Set.range (line (.inr i))) (Set.range (line (.inr j))))
  offEdge : ∀ a b, ¬ σ.edge a b → Disjoint (Set.range (line (.inl a))) (Set.range (line (.inr b)))
  s : σ.NodeLabel → (Spec (.of k) ⟶ polynomialP1 (.of k))
  t : σ.NodeLabel → (Spec (.of k) ⟶ polynomialP1 (.of k))
  nodeCart : ∀ n, IsPullback (s n) (t n) (line (.inl n.1.1)) (line (.inr n.1.2))
  rational : ∀ n, s n ≫ line (.inl n.1.1) ≫ surfaceMap q = 𝟙 _
  points : let x : σ.NodeLabel → projectiveHypersurface q :=
              fun n => (s n ≫ line (.inl n.1.1)) (IsLocalRing.closedPoint k)
           Function.Injective x ∧
           (⋃ a, Set.range (line (.inl a))) ∩ (⋃ b, Set.range (line (.inr b))) = Set.range x

theorem ArrangementSurface.labelled {D : Configuration σ k} {q : grading k d}
    (h : ArrangementSurface D q) : Nonempty (LabelledSurface D q) := by
  choose L hL he using fun a => h.contains a (D.pivot a)
  let i := projectiveHypersurfaceι q
  obtain ⟨s,t,hn,hp⟩ := D.exists_node_section_family i D.pivot L he
  exact ⟨⟨h, L, hL, he, fun a b => D.left_lines_disjoint i D.pivot L he a b,
    fun a b => D.right_lines_disjoint i D.pivot L he a b,
    D.lines_disjoint_of_not_edge i D.pivot L he, s, t,
    fun n => (hn n).1, fun n => (hn n).2, hp⟩⟩


namespace LabelledSurface

variable {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)

/-- The divisor supported on the first family, with each line counted once. -/
abbrev leftIdeal : (projectiveHypersurface q).IdealSheafData :=
  productLineIdeal fun a : σ.Left => F.line (.inl a)

/-- The divisor supported on the second family, with each line counted once. -/
abbrev rightIdeal : (projectiveHypersurface q).IdealSheafData :=
  productLineIdeal fun b : σ.Right => F.line (.inr b)

theorem line_smoothOfRelativeDimension (a : σ.LineLabel) :
    SmoothOfRelativeDimension 1 (F.line a ≫ surfaceMap q) := by
  rw [surfaceMap, ← Category.assoc, F.hom a, LineFrame.UnitMinor.embedding_structure]
  exact smooth_lineModelToSpec k

theorem line_cartier (a : σ.LineLabel) : IsEffectiveCartierDivisor (F.line a).ker := by
  have := F.surface.smooth
  have := F.closed a
  have := F.line_smoothOfRelativeDimension a
  exact isEffectiveCartierDivisor_of_smooth_curve_closedImmersion (surfaceMap q) (F.line a)

theorem leftIdeal_cartier : IsEffectiveCartierDivisor F.leftIdeal :=
  isEffectiveCartierDivisor_finset_prod _ Finset.univ fun a _ => F.line_cartier (.inl a)

theorem rightIdeal_cartier : IsEffectiveCartierDivisor F.rightIdeal :=
  isEffectiveCartierDivisor_finset_prod _ Finset.univ fun b _ => F.line_cartier (.inr b)

end LabelledSurface

#print axioms ArrangementSurface.labelled
#print axioms LabelledSurface.leftIdeal_cartier
#print axioms LabelledSurface.rightIdeal_cartier

end HartshorneC.Full
