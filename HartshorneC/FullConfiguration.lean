module

public import HartshorneC.IncidenceBertiniIntersectionNodes
public import HartshorneC.PinchLineConfiguration

/-! Finite two-family arrangements with incidence data that persist under field extension. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HartshorneC.LineFrame Stacks.ProjectiveCohomology

namespace HartshorneC.Full

/-- The labels and the incidence relation of two finite line families. -/
structure Shape where
  Left : Type
  Right : Type
  [finiteLeft : Fintype Left]
  [finiteRight : Fintype Right]
  edge : Left → Right → Prop

attribute [instance] Shape.finiteLeft Shape.finiteRight

abbrev Shape.LineLabel (σ : Shape) := σ.Left ⊕ σ.Right
abbrev Shape.NodeLabel (σ : Shape) := {ij : σ.Left × σ.Right // σ.edge ij.1 ij.2}

/-- A geometric arrangement with pairwise disjoint lines in each family.
The rank and incidence assertions also hold after coefficient extension. -/
structure Configuration (σ : Shape) (k : Type) [Field k] where
  leftLine : σ.Left → LineFrame k
  rightLine : σ.Right → LineFrame k
  left_independent_map : ∀ {K : Type} [Field K] (f : k →+* K) (i : σ.Left),
    ((leftLine i).map f).independent
  right_independent_map : ∀ {K : Type} [Field K] (f : k →+* K) (j : σ.Right),
    ((rightLine j).map f).independent
  left_skew_map : ∀ {K : Type} [Field K] (f : k →+* K),
    Pairwise (fun i j => skew ((leftLine i).map f) ((leftLine j).map f))
  right_skew_map : ∀ {K : Type} [Field K] (f : k →+* K),
    Pairwise (fun i j => skew ((rightLine i).map f) ((rightLine j).map f))
  right_not_le_left_map : ∀ {K : Type} [Field K] (f : k →+* K) (i : σ.Left) (j : σ.Right),
    ¬ ((rightLine j).map f).frameSpan ≤ ((leftLine i).map f).frameSpan
  crosses_iff_edge_map : ∀ {K : Type} [Field K] (f : k →+* K) (i : σ.Left) (j : σ.Right),
    crosses ((leftLine i).map f) ((rightLine j).map f) ↔ σ.edge i j

namespace Configuration

variable {σ : Shape} {k K L : Type} [Field k] [Field K] [Field L] (D : Configuration σ k)

def lineByLabel : σ.LineLabel → LineFrame k := Sum.elim D.leftLine D.rightLine

def baseExtend (f : k →+* K) : Configuration σ K where
  leftLine i := (D.leftLine i).map f
  rightLine j := (D.rightLine j).map f
  left_independent_map g i := D.left_independent_map (g.comp f) i
  right_independent_map g j := D.right_independent_map (g.comp f) j
  left_skew_map g := D.left_skew_map (g.comp f)
  right_skew_map g := D.right_skew_map (g.comp f)
  right_not_le_left_map g := D.right_not_le_left_map (g.comp f)
  crosses_iff_edge_map g := D.crosses_iff_edge_map (g.comp f)

theorem baseExtend_left (f : k →+* K) (i : σ.Left) :
    (D.baseExtend f).leftLine i = (D.leftLine i).map f := rfl

theorem baseExtend_right (f : k →+* K) (i : σ.Right) :
    (D.baseExtend f).rightLine i = (D.rightLine i).map f := rfl

theorem baseExtend_line (f : k →+* K) (i : σ.LineLabel) :
    (D.baseExtend f).lineByLabel i = (D.lineByLabel i).map f := by
  cases i <;> rfl

theorem baseExtend_comp (f : k →+* K) (g : K →+* L) :
    (D.baseExtend f).baseExtend g = D.baseExtend (g.comp f) := rfl

theorem left_skew : Pairwise (fun i j => skew (D.leftLine i) (D.leftLine j)) :=
  D.left_skew_map (RingHom.id k)

theorem right_skew : Pairwise (fun i j => skew (D.rightLine i) (D.rightLine j)) :=
  D.right_skew_map (RingHom.id k)

theorem right_frameSpan_not_le_left (i : σ.Left) (j : σ.Right) :
    ¬ (D.rightLine j).frameSpan ≤ (D.leftLine i).frameSpan :=
  D.right_not_le_left_map (RingHom.id k) i j

theorem crosses_iff_edge (i : σ.Left) (j : σ.Right) :
    crosses (D.leftLine i) (D.rightLine j) ↔ σ.edge i j :=
  D.crosses_iff_edge_map (RingHom.id k) i j

theorem lineByLabel_independent (i : σ.LineLabel) : (D.lineByLabel i).independent := by
  rcases i with i | i
  · exact D.left_independent_map (RingHom.id k) i
  · exact D.right_independent_map (RingHom.id k) i

def leftUnitMinor (f : k →+* K) (i : σ.Left) : ((D.leftLine i).map f).UnitMinor :=
  ((D.leftLine i).map f).nonempty_unitMinor_of_independent (D.left_independent_map f i) |>.some

def rightUnitMinor (f : k →+* K) (j : σ.Right) : ((D.rightLine j).map f).UnitMinor :=
  ((D.rightLine j).map f).nonempty_unitMinor_of_independent (D.right_independent_map f j) |>.some

def pivot : ∀ i : σ.LineLabel, (D.lineByLabel i).UnitMinor
  | .inl i => D.leftUnitMinor (RingHom.id k) i
  | .inr j => D.rightUnitMinor (RingHom.id k) j

theorem exists_node_vector (n : σ.NodeLabel) :
    ∃ v : Fin 4 → k, v ≠ 0 ∧ v ∈ (D.leftLine n.1.1).frameSpan ∧
      v ∈ (D.rightLine n.1.2).frameSpan := by
  obtain ⟨s, t, u, w, hst, h⟩ := (D.crosses_iff_edge n.1.1 n.1.2).mpr n.2
  refine ⟨(D.leftLine n.1.1).atCoords s t, ?_, ?_, ?_⟩
  · intro hzero
    obtain ⟨hs, ht⟩ := D.left_independent_map (RingHom.id k) n.1.1 s t hzero
    exact hst.elim (fun h => h.ne_zero hs) (fun h => h.ne_zero ht)
  · exact ((D.leftLine n.1.1).mem_frameSpan_iff _).mpr ⟨s, t, rfl⟩
  · exact ((D.rightLine n.1.2).mem_frameSpan_iff _).mpr ⟨u, w, h.symm⟩

/-- A crossing gives a rational scheme-theoretic node on a common closed ambient subscheme. -/
theorem exists_node_isPullback (n : σ.NodeLabel)
    (P : (D.leftLine n.1.1).UnitMinor) (Q : (D.rightLine n.1.2).UnitMinor)
    {X : Scheme} (i : X ⟶ polynomialP3 (.of k)) [Mono i]
    (a b : polynomialP1 (.of k) ⟶ X) (ha : a ≫ i = P.embedding) (hb : b ≫ i = Q.embedding) :
    ∃ (s t : Spec (.of k) ⟶ polynomialP1 (.of k)),
      IsPullback s t a b ∧ s ≫ a ≫ i ≫ projModelToSpec k 3 = 𝟙 _ := by
  obtain ⟨v, hne, hl, hr⟩ := D.exists_node_vector n
  exact P.exists_isPullback_at_rational_point Q (D.lineByLabel_independent (.inl n.1.1))
    hne hl hr (D.right_frameSpan_not_le_left n.1.1 n.1.2) i a b ha hb

theorem exists_node_isPullback_map (f : k →+* K) (n : σ.NodeLabel)
    (P : ((D.leftLine n.1.1).map f).UnitMinor) (Q : ((D.rightLine n.1.2).map f).UnitMinor)
    {X : Scheme} (i : X ⟶ polynomialP3 (.of K)) [Mono i]
    (a b : polynomialP1 (.of K) ⟶ X) (ha : a ≫ i = P.embedding) (hb : b ≫ i = Q.embedding) :
    ∃ (s t : Spec (.of K) ⟶ polynomialP1 (.of K)),
      IsPullback s t a b ∧ s ≫ a ≫ i ≫ projModelToSpec K 3 = 𝟙 _ :=
  (D.baseExtend f).exists_node_isPullback n P Q i a b ha hb

end Configuration

end HartshorneC.Full
