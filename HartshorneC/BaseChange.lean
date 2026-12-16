module

public import HartshorneC.Statement
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

universe u

/-- Pulling back an embedding along an ambient base-change square preserves
any morphism property stable under base change, applied to the structural map.
Closedness of the embedding is handled separately by Mathlib's base-change
instance. -/
theorem embedded_pullback_property
    (Φ : MorphismProperty Scheme.{u}) [Φ.IsStableUnderBaseChange]
    {X P P' S S' : Scheme.{u}}
    (i : X ⟶ P) (a : P' ⟶ P) (p : P ⟶ S) (p' : P' ⟶ S') (s : S' ⟶ S)
    (hP : IsPullback a p' p s) (hi : Φ (i ≫ p)) :
    Φ (pullback.snd i a ≫ p') := by
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    ((IsPullback.of_hasPullback i a).paste_vert hP) hi

/-- Flatness of the family, as opposed to flatness of its closed immersion,
is preserved by the chosen ambient base change. -/
theorem embedded_pullback_flat
    {X P P' S S' : Scheme.{u}}
    (i : X ⟶ P) (a : P' ⟶ P) (p : P ⟶ S) (p' : P' ⟶ S') (s : S' ⟶ S)
    (hP : IsPullback a p' p s) [Flat (i ≫ p)] :
    Flat (pullback.snd i a ≫ p') :=
  embedded_pullback_property (@Flat) i a p p' s hP inferInstance

/-- Smoothness of the family is preserved by the chosen ambient base change. -/
theorem embedded_pullback_smooth
    {X P P' S S' : Scheme.{u}}
    (i : X ⟶ P) (a : P' ⟶ P) (p : P ⟶ S) (p' : P' ⟶ S') (s : S' ⟶ S)
    (hP : IsPullback a p' p s) [Smooth (i ≫ p)] :
    Smooth (pullback.snd i a ≫ p') :=
  embedded_pullback_property (@Smooth) i a p p' s hP inferInstance

/-- The original embedded special fibre remains the embedded special fibre
after the intermediate ambient base change. This is pullback cancellation. -/
theorem embedded_pullback_special_fibre
    {X P P' P₀ C : Scheme.{u}}
    (i : X ⟶ P) (a : P' ⟶ P) (a₀ : P₀ ⟶ P') (i₀ : C ⟶ P₀) (f₀ : C ⟶ X)
    (h₀ : IsPullback f₀ i₀ i (a₀ ≫ a)) :
    IsPullback
      (pullback.lift f₀ (i₀ ≫ a₀) (by simpa only [Category.assoc] using h₀.w))
      i₀ (pullback.snd i a) a₀ := by
  apply IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback i a)
  simpa only [pullback.lift_fst] using h₀

/-- A flat embedded family with a prescribed embedded special fibre gives
a flat embedded family over any intermediate base change. -/
theorem exists_flat_embedded_baseChange
    {X P P' P₀ C S S' : Scheme.{u}}
    (i : X ⟶ P) (a : P' ⟶ P) (p : P ⟶ S) (p' : P' ⟶ S') (s : S' ⟶ S)
    (hP : IsPullback a p' p s)
    [IsClosedImmersion i] [Flat (i ≫ p)]
    (a₀ : P₀ ⟶ P') (i₀ : C ⟶ P₀) (f₀ : C ⟶ X)
    (h₀ : IsPullback f₀ i₀ i (a₀ ≫ a)) :
    ∃ (X' : Scheme.{u}) (j : X' ⟶ P') (f : C ⟶ X'),
      IsClosedImmersion j ∧ Flat (j ≫ p') ∧ IsPullback f i₀ j a₀ := by
  refine ⟨pullback i a, pullback.snd i a,
    pullback.lift f₀ (i₀ ≫ a₀) (by simpa only [Category.assoc] using h₀.w),
    inferInstance, embedded_pullback_flat i a p p' s hP, ?_⟩
  exact embedded_pullback_special_fibre i a a₀ i₀ f₀ h₀

/-- Factor the map to the residue field and restrict the flat family
to the intermediate base, keeping the specified embedded fibre. -/
theorem HasFlatEmbeddedLift.restrict {k R A : CommRingCat} {C : Scheme}
    {i : C ⟶ P3 k} {red : R ⟶ k} (h : HasFlatEmbeddedLift i red)
    (f : R ⟶ A) (g : A ⟶ k) (heq : f ≫ g = red) : HasFlatEmbeddedLift i g := by
  obtain ⟨X, j, u, hj, hjflat, hpb⟩ := h
  subst red
  rw [ambientMap_comp] at hpb
  exact exists_flat_embedded_baseChange j (ambientMap f) (structureMap R)
    (structureMap A) (Spec.map f) (ambientMap_cartesian f) (ambientMap g) i u hpb

end HartshorneC
