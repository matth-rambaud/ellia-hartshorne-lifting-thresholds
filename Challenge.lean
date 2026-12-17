module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Field.ZMod

/-!
# Embedded lifting through finite Witt rings

For the prime field, the Witt ring of length n is ℤ/pⁿℤ. We quantify over
positive lengths and all reduction maps. The same embedding works at every
length. The universal statement modulo four permits disconnected curves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

/-- The homogeneous degree grading of the polynomial ring in four variables. -/
abbrev grading (R : Type) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 4) R

noncomputable instance (R : Type) [CommRing R] : GradedRing (grading R) :=
  MvPolynomial.gradedAlgebra

/-- Projective three-space over the integers as the Proj of that graded ring. -/
noncomputable def universalProjectiveSpace : Scheme := Proj (grading ℤ)

/-- The structural morphism to the spectrum of the integers. -/
noncomputable def universalStructure : universalProjectiveSpace ⟶ Spec (.of ℤ) :=
  Proj.toSpecZero (grading ℤ) ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (grading ℤ)).comp MvPolynomial.C))

/-- The canonical morphism from the spectrum of a ring to Spec ℤ. -/
noncomputable def fromIntegers (R : CommRingCat) : Spec R ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom R))

theorem fromIntegers_naturality {R S : CommRingCat} (f : R ⟶ S) :
    Spec.map f ≫ fromIntegers R = fromIntegers S := by
  rw [fromIntegers, fromIntegers, ← Spec.map_comp]
  congr 1
  ext n
  simp

/-- Projective three-space over `R`, by base change from polynomial Proj over the integers. -/
noncomputable abbrev P3 (R : CommRingCat) : Scheme := pullback universalStructure (fromIntegers R)

/-- The second projection of the base change to Spec R. -/
noncomputable def structureMap (R : CommRingCat) : P3 R ⟶ Spec R :=
  pullback.snd universalStructure (fromIntegers R)

/-- The map of projective spaces induced by a coefficient homomorphism. -/
noncomputable def ambientMap {R S : CommRingCat} (f : R ⟶ S) : P3 S ⟶ P3 R :=
  pullback.lift (pullback.fst universalStructure (fromIntegers S)) (structureMap S ≫ Spec.map f)
    (by rw [Category.assoc, fromIntegers_naturality]; exact pullback.condition)

/-- A flat embedded lift with the specified special fibre, expressed by a Cartesian square. -/
def HasFlatEmbeddedLift {k : CommRingCat} {C : Scheme} (i : C ⟶ P3 k) {R : CommRingCat} (red : R ⟶ k) : Prop :=
  ∃ (X : Scheme) (j : X ⟶ P3 R) (u : C ⟶ X),
    IsClosedImmersion j ∧ Flat (j ≫ structureMap R) ∧ IsPullback u i j (ambientMap red)

/-- Every smooth space curve over the field of two elements admits a smooth
embedded lift of relative dimension one modulo four. -/
theorem smooth_lift_mod_four {C : Scheme} (i : C ⟶ P3 (.of (ZMod 2)))
    (hi : IsClosedImmersion i)
    (hs : SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod 2))))
    (red : ZMod 4 →+* ZMod 2) :
    ∃ (X : Scheme) (j : X ⟶ P3 (.of (ZMod 4))) (u : C ⟶ X),
      IsClosedImmersion j ∧ SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod 4))) ∧
      IsPullback u i j (ambientMap (CommRingCat.ofHom red)) := by
  sorry

/-- Every prime has a smooth geometrically integral space curve whose flat embedded lifts
exist exactly through length two at `p = 2` and through length one at odd primes. -/
theorem finite_witt_lengths (p : ℕ) (hp : p.Prime) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ (n : ℕ), 0 < n → ∀ red : ZMod (p ^ n) →+* ZMod p,
        (HasFlatEmbeddedLift i (CommRingCat.ofHom red) ↔ n ≤ if p = 2 then 2 else 1) := by
  sorry

end HartshorneC
