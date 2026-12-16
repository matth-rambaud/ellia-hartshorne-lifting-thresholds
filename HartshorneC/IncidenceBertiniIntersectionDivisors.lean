module

public import HartshorneC.IncidenceBertiniIntersectionIdeals
public import HartshorneC.SurfaceNodes

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC.LabelledSurface

open Configuration

variable {p d : ℕ} {k : Type} [Field k] {ι : ZMod p →+* k} {D : Configuration ι}
  {q : grading k d} (S : LabelledSurface D q)
  [Fintype (PrimePoint p)] [Fintype (PrimeLine p)]

/-- At a labelled node, the products of the line ideals in the two
families generate the maximal ideal of the surface stalk. -/
theorem product_line_ideals_stalk_sup_eq_maximalIdeal (n : NodeLabel ι) :
    let c : Spec (.of k) := IsLocalRing.closedPoint k
    let x := S.line (.inr n.1.2) (S.t n c)
    IdealSheafData.stalk (∏ a : Option (PrimePoint p), (S.line (.inl a)).ker) x ⊔
      IdealSheafData.stalk (∏ b : Bool ⊕ PrimeLine p, (S.line (.inr b)).ker) x =
      IsLocalRing.maximalIdeal ((projectiveHypersurface q).presheaf.stalk x) := by
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  let x := S.line (.inr n.1.2) (S.t n c)
  have hxL : x ∈ Set.range (S.line (.inl n.1.1)) :=
    ⟨S.s n c, congrArg (fun m : Spec (.of k) ⟶ projectiveHypersurface q => m c) (S.nodeCart n).w⟩
  have hxR : x ∈ Set.range (S.line (.inr n.1.2)) := ⟨S.t n c, rfl⟩
  have hL : IdealSheafData.stalk (∏ a : Option (PrimePoint p), (S.line (.inl a)).ker) x =
      IdealSheafData.stalk (S.line (.inl n.1.1)).ker x :=
    stalkIdeal_prod_ker_eq_of_unique (fun a => S.line (.inl a)) (fun a => S.closed _)
      n.1.1 (fun _ ha hx => Set.disjoint_left.mp (S.leftDisjoint ha.symm) hxL hx)
  have hR : IdealSheafData.stalk (∏ b : Bool ⊕ PrimeLine p, (S.line (.inr b)).ker) x =
      IdealSheafData.stalk (S.line (.inr n.1.2)).ker x :=
    stalkIdeal_prod_ker_eq_of_unique (fun b => S.line (.inr b)) (fun b => S.closed _)
      n.1.2 (fun _ hb hx => Set.disjoint_left.mp (S.rightDisjoint hb.symm) hxR hx)
  dsimp only
  rw [hL, hR]
  have := S.closed (.inl n.1.1)
  have := S.closed (.inr n.1.2)
  exact node_stalk_ideals_sup_eq_maximalIdeal (S.nodeCart n)

/-- Away from the node set, one line family is absent on the stalk. -/
theorem product_line_ideals_stalk_eq_top_off_nodes (x : projectiveHypersurface q)
    (hx : x ∉ Set.range (fun n : NodeLabel ι =>
      (S.s n ≫ S.line (.inl n.1.1)) (IsLocalRing.closedPoint k))) :
    IdealSheafData.stalk (∏ a : Option (PrimePoint p), (S.line (.inl a)).ker) x = ⊤ ∨
      IdealSheafData.stalk (∏ b : Bool ⊕ PrimeLine p, (S.line (.inr b)).ker) x = ⊤ := by
  rw [← S.points.2] at hx
  by_cases h : x ∈ (⋃ a : Option (PrimePoint p), Set.range (S.line (.inl a)))
  · right
    refine stalkIdeal_prod_ker_eq_top (fun b => S.line (.inr b)) (fun b => S.closed _) ?_
    exact fun b hb => hx ⟨h, Set.mem_iUnion_of_mem b hb⟩
  · left
    refine stalkIdeal_prod_ker_eq_top (fun a => S.line (.inl a)) (fun a => S.closed _) ?_
    exact fun a ha => h (Set.mem_iUnion_of_mem a ha)

end HartshorneC.LabelledSurface
