module

public import HartshorneC.FullCubicConfiguration
public import HartshorneC.FullLineRecovery
public import HartshorneC.PrimePlaneConfiguration

/-! Recovered lifts of the full arrangement restrict to the marked cyclic grid. -/

@[expose] public noncomputable section

namespace HartshorneC.Full

theorem commonSection_transport
    {A K : Type} [CommRing A] [Field K] {s : A →+* K}
    {P P' Q Q' : LineFrame K} (hP : P = P') (hQ : Q = Q')
    (a : ProjectiveLineLift s P) (b : ProjectiveLineLift s Q)
    (h : a.HasCommonSection b) :
    (hP ▸ a : ProjectiveLineLift s P').HasCommonSection (hQ ▸ b) := by
  cases hP
  cases hQ
  exact h

/-- Every marked lift and crossing is the restriction of one of the
recovered lifts and crossings in the larger arrangement. -/
def Configuration.LineLifts.restrictToMarked {p : ℕ} [Fact p.Prime] {A K : Type}
    [CommRing A] [Field K] {f : PrimePlane.CubicField p →+* K} {s : A →+* K}
    (h : (cubicConfiguration p).LineLifts f s) (b : PrimePlane.CubicBasis p) :
    (PrimePlane.markedConfiguration b).MarkedLines f s := by
  let l := PrimePlane.leftMark b
  let r := PrimePlane.rightMark b
  have hl (i : Option (PrimePoint p)) :
      ((cubicConfiguration p).leftLine (l i)).map f =
        ((PrimePlane.markedConfiguration b).leftLine i).map f :=
    congrArg (fun L => L.map f) (PrimePlane.markedConfiguration_leftLine b i).symm
  have hr (j : Bool ⊕ PrimeLine p) :
      ((cubicConfiguration p).rightLine (r j)).map f =
        ((PrimePlane.markedConfiguration b).rightLine j).map f :=
    congrArg (fun L => L.map f) (PrimePlane.markedConfiguration_rightLine b j).symm
  refine ⟨fun i => hl i ▸ h.left (l i), fun j => hr j ▸ h.right (r j), ?_⟩
  intro i j hij
  exact commonSection_transport (hl i) (hr j) _ _
    (h.crossing (l i) (r j) ((PrimePlane.marked_edge_iff b i j).mpr hij))

#print axioms Configuration.LineLifts.restrictToMarked

end HartshorneC.Full
