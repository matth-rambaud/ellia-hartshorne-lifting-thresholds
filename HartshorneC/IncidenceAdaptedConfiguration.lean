module

public import HartshorneC.IncidenceAdaptedAxes
public import HartshorneC.Configuration

@[expose] public section

namespace HartshorneC.Configuration

open scoped Matrix
open LineFrame

variable {p : ℕ} {R k K : Type*} [CommRing R] [Field k] [Field K]
variable {ι : ZMod p →+* k} (A : Configuration ι)
variable (η : k →+* K) (red : R →+* K) [IsLocalHom red]

/-- Arbitrary lifts of the labelled two-column frames, with primitive
intersection sections along the edges, have an adapted presentation. -/
theorem exists_framedLift_of_crosses
    (left : Option (PrimePoint p) → LineFrame R)
    (right : Bool ⊕ PrimeLine p → LineFrame R)
    (hLeft : ∀ i, (left i).map red = (A.leftLine i).map η)
    (hRight : ∀ L, (right L).map red = (A.rightLine L).map η)
    (hEdge : ∀ i L, edge ι i L → (left i).crosses (right L)) :
    Nonempty (A.FramedLift η red) := by
  let U := right (.inl false)
  let V := right (.inl true)
  let S := left none
  have hU : U.map red = axisU := by simpa [U, rightLine] using hRight (.inl false)
  have hV : V.map red = axisV := by simpa [V, rightLine] using hRight (.inl true)
  have hS : S.map red = LineFrame.star := by simpa [S, leftLine] using hLeft none
  obtain ⟨B⟩ := exists_adapted red hU hV hS
    (hEdge none (.inl false) trivial) (hEdge none (.inl true) trivial)
  let M := B.transformMatrix
  have reduction (L : LineFrame R) : (L.transform M).map red = L.map red := by
    simp [M, B.transform_reduction]
  have crossing (i L) (h : edge ι i L) :
      ((left i).transform M).crosses ((right L).transform M) :=
    (crosses_transform_iff B.transform_unit _ _).mpr (hEdge i L h)
  have joinData (i : PrimePoint p) :
      ∃ x y : R, red x = η (A.chart.x i) ∧ red y = η (A.chart.y i) ∧
        ((left (some i)).transform M).HasRebase (join x y) := by
    have hc : ((left (some i)).transform M).map red = join (η (A.chart.x i)) (η (A.chart.y i)) := by
      rw [reduction, hLeft]
      simp [leftLine]
    have hId : ((left (some i)).transform M).HasRebase ((left (some i)).transform M) :=
      HasRebase.refl _
    exact normalize_join red hc
      ((HasRebase.crosses_iff red hId B.U_rebase).mpr (crossing (some i) (.inl false) trivial))
      ((HasRebase.crosses_iff red hId B.V_rebase).mpr (crossing (some i) (.inl true) trivial))
  have graphData (L : PrimeLine p) :
      ∃ c d f g : R, red c = η (A.scale L * A.slope L) ∧
        red d = η (A.scale L * A.intercept L) ∧ red f = 0 ∧ red g = η (A.scale L) ∧
        ((right (.inr L)).transform M).HasRebase (graph c d f g) := by
    apply normalize_graph red
    rw [reduction, hRight]
    simp only [rightLine, map_graph, map_zero]
  choose x y hx hy hjoin using joinData
  choose c d f g hc hd hf hg hgraph using graphData
  exact ⟨{ x := x, y := y, c := c, d := d, f := f, g := g
           hx := hx, hy := hy, hc := hc, hd := hd, hg := hg
           atStar := fun L =>
             (HasRebase.crosses_iff red B.star_rebase (hgraph L)).mpr
               (crossing none (.inr L) trivial)
           atJoin := fun L i h =>
             (HasRebase.crosses_iff red (hjoin i) (hgraph L)).mpr
               (crossing (some i) (.inr L) h) }⟩

/-- The projective line configuration forces the characteristic for any
lift with the indicated primitive intersection sections. -/
theorem forces_characteristic_of_crosses
    (left : Option (PrimePoint p) → LineFrame R)
    (right : Bool ⊕ PrimeLine p → LineFrame R)
    (hLeft : ∀ i, (left i).map red = (A.leftLine i).map η)
    (hRight : ∀ L, (right L).map red = (A.rightLine L).map η)
    (hEdge : ∀ i L, edge ι i L → (left i).crosses (right L)) :
    (p : R) = 0 := by
  obtain ⟨D⟩ := A.exists_framedLift_of_crosses η red left right hLeft hRight hEdge
  exact D.forces_characteristic

/-- The coordinate bases of the lifted lines may be chosen independently.
Only their reductions as two-dimensional subspaces have to agree. -/
theorem exists_framedLift_of_reduced_rebases
    (surj : Function.Surjective red)
    (left : Option (PrimePoint p) → LineFrame R)
    (right : Bool ⊕ PrimeLine p → LineFrame R)
    (hLeft : ∀ i, ((left i).map red).HasRebase ((A.leftLine i).map η))
    (hRight : ∀ L, ((right L).map red).HasRebase ((A.rightLine L).map η))
    (hEdge : ∀ i L, edge ι i L → (left i).crosses (right L)) :
    Nonempty (A.FramedLift η red) := by
  choose left' rebasedLeft hLeft' using fun i => exists_rebase_lift red surj (hLeft i)
  choose right' rebasedRight hRight' using fun L => exists_rebase_lift red surj (hRight L)
  exact A.exists_framedLift_of_crosses η red left' right' hLeft' hRight'
    (fun i L h => (HasRebase.crosses_iff red (rebasedLeft i) (rebasedRight L)).mpr (hEdge i L h))

theorem forces_characteristic_of_reduced_rebases
    (surj : Function.Surjective red)
    (left : Option (PrimePoint p) → LineFrame R)
    (right : Bool ⊕ PrimeLine p → LineFrame R)
    (hLeft : ∀ i, ((left i).map red).HasRebase ((A.leftLine i).map η))
    (hRight : ∀ L, ((right L).map red).HasRebase ((A.rightLine L).map η))
    (hEdge : ∀ i L, edge ι i L → (left i).crosses (right L)) : (p : R) = 0 := by
  obtain ⟨D⟩ := A.exists_framedLift_of_reduced_rebases η red surj left right hLeft hRight hEdge
  exact D.forces_characteristic

end HartshorneC.Configuration
