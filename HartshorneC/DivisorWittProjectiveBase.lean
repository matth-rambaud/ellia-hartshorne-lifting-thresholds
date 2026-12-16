module

public import HartshorneC.DivisorWittProjectiveLift
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso

/-! The two projective spaces in the first Witt lifting problem form the
actual Cartesian change-of-coefficients square. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjBaseChange Stacks.Thickenings

namespace HartshorneC.WittCurve

universe u

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Change of coefficients on the projective space used by the
homogeneous coordinate calculations. -/
def wittProjectiveMap (f : A →+* B) : wittProjectiveSpace B ⟶ wittProjectiveSpace A :=
  (polynomialComparison B 3).iso.inv ≫ projectiveSpaceOverRingMap 3 (CommRingCat.ofHom f) ≫
    (polynomialComparison A 3).iso.hom

/-- The projective coefficient change is Cartesian over the map of
spectra. -/
theorem isPullback_wittProjectiveMap (f : A →+* B) :
    IsPullback (wittProjectiveMap f) (wittProjectiveStructure B) (wittProjectiveStructure A)
      (Spec.map (CommRingCat.ofHom f)) := by
  refine (isPullback_projectiveSpaceOverMap 3 (Spec.map (CommRingCat.ofHom f))).of_iso
    (polynomialComparison B 3).iso (polynomialComparison A 3).iso (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · change projectiveSpaceOverRingMap 3 (CommRingCat.ofHom f) ≫ _ = _ ≫ _
    rw [wittProjectiveMap, (polynomialComparison B 3).iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id]
    exact (polynomialComparison B 3).toBase.symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (polynomialComparison A 3).toBase.symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

variable (k : Type u) [Field k] [CharP k 2] [PerfectRing k 2]

/-- The projective reduction from the first Witt ring to its residue
field is a first-order thickening. -/
theorem isFirstOrderThickening_witt_projective :
    IsFirstOrderThickening (wittProjectiveMap (wittTwoReduction k)) :=
  isFirstOrderThickening_witt_fibre _ (isPullback_wittProjectiveMap (wittTwoReduction k))

instance wittProjectiveMap_isClosedImmersion :
    IsClosedImmersion (wittProjectiveMap (wittTwoReduction k)) :=
  (isFirstOrderThickening_witt_projective k).1

#print axioms isPullback_wittProjectiveMap
#print axioms isFirstOrderThickening_witt_projective

end HartshorneC.WittCurve
