module

public import HartshorneC.DivisorWittEmbeddedLift
public import HartshorneC.IncidenceWittZMod

/-! Flat embedded lifts modulo four for smooth curves in projective
three-space over the field of two elements. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC

/-- Every closed embedding of a smooth curve in projective three-space over
`ZMod 2` has a flat closed embedded lift over `ZMod 4`. -/
theorem hasFlatEmbeddedLift_zmod_four_of_smooth_curve
    {X : Scheme} (j : X ⟶ P3 (.of (ZMod 2))) [IsClosedImmersion j]
    [SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod 2)))]
    (red : ZMod 4 →+* ZMod 2) :
    HasFlatEmbeddedLift j (CommRingCat.ofHom red) :=
  WittCurve.hasFlatEmbeddedLift_zmod_four_of_witt
    (fun j => WittCurve.exists_flat_embedded_firstWitt j) j red

#print axioms hasFlatEmbeddedLift_zmod_four_of_smooth_curve

end HartshorneC
