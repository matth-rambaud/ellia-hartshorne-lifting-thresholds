module

public import HartshorneC.PrimeTwo
public import HartshorneC.IncidenceSmoothLift

/-! Smooth embedded lifts modulo four and a sharp counterexample modulo eight. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

/-- In the specified ambient space the smooth lift has relative dimension
one, with the original embedding as its Cartesian special fibre. -/
theorem exists_smooth_space_curve_mod_four
    {C : Scheme} (i : C ⟶ P3 (.of (ZMod 2))) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2)))]
    (red : ZMod 4 →+* ZMod 2) :
    ∃ (X : Scheme) (j : X ⟶ P3 (.of (ZMod 4))) (u : C ⟶ X),
      IsClosedImmersion j ∧ SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod 4))) ∧
      IsPullback u i j (ambientMap (CommRingCat.ofHom red)) :=
  (hasFlatEmbeddedLift_zmod_four_of_smooth_curve i red).exists_smoothOfRelativeDimension_zmod_four
    inferInstance

/-- Every closed embedding of a smooth curve in projective three-space over
the field of two elements admits a smooth embedded lift modulo four. -/
theorem smooth_embedded_lift_mod_four
    {C : Scheme} (i : C ⟶ P3 (.of (ZMod 2))) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2)))]
    (red : ZMod 4 →+* ZMod 2) :
    HasSmoothEmbeddedLift i (CommRingCat.ofHom red) :=
  (hasFlatEmbeddedLift_zmod_four_of_smooth_curve i red).hasSmoothEmbeddedLift_zmod_four
    (SmoothOfRelativeDimension.smooth 1 _)

/-- One nonempty, smooth, geometrically integral prime-field space curve lifts
smoothly modulo four and has no flat embedded lift modulo eight. -/
theorem exists_smooth_mod_four_no_flat_mod_eight :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod 2))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod 2))) ∧
      (∀ r : ZMod 4 →+* ZMod 2, HasSmoothEmbeddedLift i (CommRingCat.ofHom r)) ∧
      ∀ r : ZMod 8 →+* ZMod 2, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom r) := by
  obtain ⟨C, i, hC, hi, hs, hg, hno⟩ := Full.exists_no_zmod_eight
  let : IsClosedImmersion i := hi
  let : SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))) := hs
  exact ⟨C, i, hC, hi, hs, hg, smooth_embedded_lift_mod_four i, hno⟩

#print axioms exists_smooth_space_curve_mod_four
#print axioms smooth_embedded_lift_mod_four
#print axioms exists_smooth_mod_four_no_flat_mod_eight

end HartshorneC
