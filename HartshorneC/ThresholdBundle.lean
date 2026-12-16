module
public import HartshorneC.GeoPrimeSquare
public import HartshorneC.SmoothFour

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HartshorneC

theorem embedded_lifting_thresholds :
    (∀ (p : ℕ) (_ : p.Prime) (_ : p ≠ 2),
      ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
        Nonempty C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
        GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
        ∀ red : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red)) ∧
    (∀ (C : Scheme) (i : C ⟶ P3 (.of (ZMod 2))),
      IsClosedImmersion i →
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))) →
      ∀ red : ZMod 4 →+* ZMod 2,
        ∃ (X : Scheme) (j : X ⟶ P3 (.of (ZMod 4))) (u : C ⟶ X),
          IsClosedImmersion j ∧
          SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod 4))) ∧
          IsPullback u i j (ambientMap (CommRingCat.ofHom red))) ∧
    (∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod 2))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod 2))) ∧
      ∀ red : ZMod 8 →+* ZMod 2, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red)) := by
  refine ⟨?_,?_,Full.exists_no_zmod_eight⟩
  · intro p hp h₂
    exact odd_prime_square_geometrically_integral p hp h₂
  · intro C i hi hs red
    exact exists_smooth_space_curve_mod_four i red

#print axioms embedded_lifting_thresholds
end HartshorneC
