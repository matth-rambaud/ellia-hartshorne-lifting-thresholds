module

public import HartshorneC.Recovery
public import HartshorneC.UniformSurface
public import HartshorneC.DivisorUniformLabelledBound
public import HartshorneC.PinchExtendConclusion

/-! The two uniform degree bounds and the direct proof of
Ellia and Hartshorne's Conjecture C. -/

@[expose] public noncomputable section

open AlgebraicGeometry

namespace HartshorneC

/-- After choosing the initial configuration, one degree works for every
extension field and every smooth surface containing the extended lines. -/
theorem eventually_good : EventuallyGoodLabelledSurfaces LabelledSurface.Good := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  intro k D
  obtain ⟨b,hb⟩ := D.eventually_union_vanishing
  obtain ⟨c,hc⟩ := D.exists_labelledSurface_interpolates
  refine ⟨max b c, ?_⟩
  intro K _ η d hd q F
  have : SmoothOfRelativeDimension 2 (surfaceMap q) := F.surface.smooth
  obtain ⟨e⟩ := surfaceCanonical q F.surface.nonzero
  exact ⟨hb K η d ((le_max_left _ _).trans hd) q F, hc η ((le_max_right _ _).trans hd) F e⟩

/-- In every prime characteristic there is a smooth geometrically integral
space curve without an embedded flat lift to a characteristic-zero DVR,
even allowing an arbitrary extension of the residue field and arbitrary
ramification. -/
theorem counterexample : ConjectureC :=
  conjectureC_of_eventually_good LabelledSurface.Good eventually_good
    (fun F h => F.fieldExtended_of_good h)

end HartshorneC
