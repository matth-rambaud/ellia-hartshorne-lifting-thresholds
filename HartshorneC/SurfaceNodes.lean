module

public import HartshorneC.ArrangementSurface
public import HartshorneC.IncidenceBertiniIntersectionFamily

/-! A projective smooth surface carrying the arrangement, with an
injectively labelled family of scheme-theoretically reduced rational nodes. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology

namespace HartshorneC

open Configuration

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} {k : Type} [Field k] {ι : ZMod p →+* k} (D : Configuration ι)
    (q : grading k d)

def Configuration.pivot : ∀ l : LineLabel p, (D.lineByLabel l).UnitMinor
  | .inl i => D.leftUnitMinor (RingHom.id k) i
  | .inr i => D.rightUnitMinor (RingHom.id k) i

/-- All labels refer to the same copies of the projective line and
the points on them in all three assertions on intersections. -/
structure LabelledSurface where
  surface : ArrangementSurface D q
  line : LineLabel p → (polynomialP1 (.of k) ⟶ projectiveHypersurface q)
  closed : ∀ l, IsClosedImmersion (line l)
  hom : ∀ l, line l ≫ projectiveHypersurfaceι q = (D.pivot l).embedding
  leftDisjoint : Pairwise (fun i j => Disjoint (Set.range (line (.inl i))) (Set.range (line (.inl j))))
  rightDisjoint : Pairwise (fun i j => Disjoint (Set.range (line (.inr i))) (Set.range (line (.inr j))))
  offEdge : ∀ a b, ¬ edge ι a b → Disjoint (Set.range (line (.inl a))) (Set.range (line (.inr b)))
  s : NodeLabel ι → (Spec (.of k) ⟶ polynomialP1 (.of k))
  t : NodeLabel ι → (Spec (.of k) ⟶ polynomialP1 (.of k))
  nodeCart : ∀ n, IsPullback (s n) (t n) (line (.inl n.1.1)) (line (.inr n.1.2))
  rational : ∀ n, s n ≫ line (.inl n.1.1) ≫ surfaceMap q = 𝟙 _
  points : let x : NodeLabel ι → projectiveHypersurface q :=
              fun n => (s n ≫ line (.inl n.1.1)) (IsLocalRing.closedPoint k)
           Function.Injective x ∧
           (⋃ a, Set.range (line (.inl a))) ∩ (⋃ b, Set.range (line (.inr b))) = Set.range x

theorem ArrangementSurface.labelled {D : Configuration ι} {q : grading k d}
    (h : ArrangementSurface D q) : Nonempty (LabelledSurface D q) := by
  choose L hL he using fun a => h.contains a (D.pivot a)
  let i := projectiveHypersurfaceι q
  obtain ⟨s,t,hn,hp⟩ := D.exists_node_section_family i D.pivot L he
  exact ⟨⟨h, L, hL, he, fun a b => D.left_lines_disjoint i D.pivot L he a b,
    fun a b => D.right_lines_disjoint i D.pivot L he a b,
    D.lines_disjoint_of_not_edge i D.pivot L he, s, t,
    fun n => (hn n).1, fun n => (hn n).2, hp⟩⟩

theorem exists_labelled_surface (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (_ : IsAlgClosed K)
      (ι : ZMod p →+* K) (D : Configuration ι) (d : ℕ) (q : grading K d),
      N ≤ d ∧ Nonempty (LabelledSurface D q) := by
  obtain ⟨K, hK, hchar, hcl, ι, D, d, q, hd, hq⟩ := exists_arrangement_surface p hp N
  exact ⟨K, hK, hchar, hcl, ι, D, d, q, hd, hq.labelled⟩

end HartshorneC
