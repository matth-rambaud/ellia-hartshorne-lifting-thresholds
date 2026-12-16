module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Field.ZMod

/-! Statement of the embedded lifting problem using actual Mathlib schemes. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

abbrev grading (R : Type) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 4) R

noncomputable instance (R : Type) [CommRing R] : GradedRing (grading R) :=
  MvPolynomial.gradedAlgebra

noncomputable def universalProjectiveSpace : Scheme := Proj (grading ℤ)

noncomputable def universalStructure : universalProjectiveSpace ⟶ Spec (.of ℤ) :=
  Proj.toSpecZero (grading ℤ) ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (grading ℤ)).comp MvPolynomial.C))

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

noncomputable def structureMap (R : CommRingCat) : P3 R ⟶ Spec R :=
  pullback.snd universalStructure (fromIntegers R)

noncomputable def ambientMap {R S : CommRingCat} (f : R ⟶ S) : P3 S ⟶ P3 R :=
  pullback.lift (pullback.fst universalStructure (fromIntegers S)) (structureMap S ≫ Spec.map f)
    (by rw [Category.assoc, fromIntegers_naturality]; exact pullback.condition)

theorem ambientMap_structure {R S : CommRingCat} (f : R ⟶ S) :
    ambientMap f ≫ structureMap R = structureMap S ≫ Spec.map f := by
  unfold ambientMap structureMap
  exact pullback.lift_snd _ _ _

theorem ambientMap_fst {R S : CommRingCat} (f : R ⟶ S) :
    ambientMap f ≫ pullback.fst universalStructure (fromIntegers R) =
      pullback.fst universalStructure (fromIntegers S) := by
  unfold ambientMap
  exact pullback.lift_fst _ _ _

theorem ambientMap_comp {R S T : CommRingCat} (f : R ⟶ S) (g : S ⟶ T) :
    ambientMap (f ≫ g) = ambientMap g ≫ ambientMap f := by
  apply pullback.hom_ext
  · rw [ambientMap_fst, Category.assoc, ambientMap_fst, ambientMap_fst]
  · change ambientMap (f ≫ g) ≫ structureMap R = (ambientMap g ≫ ambientMap f) ≫ structureMap R
    rw [ambientMap_structure, Category.assoc, ambientMap_structure, ← Category.assoc,
      ambientMap_structure, Spec.map_comp, Category.assoc]

theorem ambientMap_cartesian {R S : CommRingCat} (f : R ⟶ S) :
    IsPullback (ambientMap f) (structureMap S) (structureMap R) (Spec.map f) := by
  apply IsPullback.of_right _ (ambientMap_structure f)
    (IsPullback.of_hasPullback universalStructure (fromIntegers R))
  rw [ambientMap_fst, fromIntegers_naturality]
  exact IsPullback.of_hasPullback universalStructure (fromIntegers S)

/-- A flat embedded lift with the specified special fibre, expressed by a Cartesian square. -/
def HasFlatEmbeddedLift {k : CommRingCat} {C : Scheme} (i : C ⟶ P3 k) {R : CommRingCat} (red : R ⟶ k) : Prop :=
  ∃ (X : Scheme) (j : X ⟶ P3 R) (u : C ⟶ X),
    IsClosedImmersion j ∧ Flat (j ≫ structureMap R) ∧ IsPullback u i j (ambientMap red)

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
  sorry

end HartshorneC
