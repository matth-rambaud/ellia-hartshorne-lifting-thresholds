module

public import HartshorneC.DivisorWittProjectiveBase
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The empty embedded curve lifts to the empty closed subscheme. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HartshorneC.WittCurve

universe u

variable {S T T₀ X : Scheme.{u}} (p : T ⟶ S) [Flat p] (ρ : T₀ ⟶ T) (j : X ⟶ T₀)
  [IsEmpty X]

/-- The specified cartesian special fibre for the empty closed immersion. -/
theorem exists_flat_closed_image_of_empty :
    ∃ (Y : Scheme.{u}) (m : Y ⟶ T) (s : X ⟶ Y),
      IsClosedImmersion m ∧ Flat (m ≫ p) ∧ IsPullback j s ρ m := by
  let Y := (⊥ : T.Opens).toScheme
  let : IsEmpty (↑Y : Type u) := ⟨fun y => y.property⟩
  let m : Y ⟶ T := (⊥ : T.Opens).ι
  let hX : IsInitial X := isInitialOfIsEmpty
  let s := hX.to Y
  let : IsEmpty (↑(pullback ρ m : Scheme.{u}) : Type u) :=
    ⟨fun x => isEmptyElim (pullback.snd ρ m x)⟩
  let e : X ≅ pullback ρ m := hX.uniqueUpToIso isInitialOfIsEmpty
  exact ⟨Y, m, s, inferInstance, inferInstance,
    IsPullback.of_iso_pullback ⟨hX.hom_ext _ _⟩ e (hX.hom_ext _ _) (hX.hom_ext _ _)⟩

#print axioms exists_flat_closed_image_of_empty

end HartshorneC.WittCurve
