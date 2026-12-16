module

public import HartshorneC.OddTranslateLift
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.MatrixSubstitution
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.ProjectiveCohomology
open Stacks.AlgebraicGeometry.ProjBaseChange
namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def spaceIso (R : CommRingCat) : P3 R ≅ projectiveSpaceOverRing 3 R :=
  projectiveModelIso R ≪≫ (polynomialComparison R 3).iso.symm

theorem spaceIso_base (R : CommRingCat) :
    (spaceIso R).hom ≫ (projectiveSpaceOverRing 3 R ↘ Spec R) = structureMap R := by
  have he : (polynomialComparison R 3).iso.hom ≫ projModelToSpec R 3 =
      (projectiveSpaceOverRing 3 R ↘ Spec R) := by
    rw [← projToSpecCoeff_eq_projModelToSpec]
    exact (polynomialComparison R 3).toBase
  rw [← he]
  simp [spaceIso, projectiveModelIso_hom_structure]

theorem spaceIso_map {R S : CommRingCat} (q : R ⟶ S) :
    ambientMap q ≫ (spaceIso R).hom =
      (spaceIso S).hom ≫ projectiveSpaceOverRingMap 3 q := by
  simp only [spaceIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    projectiveModelIso_hom_naturality]
  rw [Category.assoc, projModelMap_comp_polynomialComparison_iso_inv, Category.assoc]
  rfl

def move (R : CommRingCat) (M : Matrix.GeneralLinearGroup (Fin 4) R) : P3 R ≅ P3 R :=
  spaceIso R ≪≫ (projectiveSpaceMatrixToAut R 3 M).asIso ≪≫ (spaceIso R).symm

theorem move_base (R : CommRingCat) (M : Matrix.GeneralLinearGroup (Fin 4) R) :
    (move R M).hom ≫ structureMap R = structureMap R := by
  rw [← spaceIso_base]
  simp [move]
  exact projectiveSpaceMatrixToAut_hom_comp_structureMorphism R 3 M

theorem move_map {R S : CommRingCat} (q : R ⟶ S) (M : Matrix.GeneralLinearGroup (Fin 4) R) :
    ambientMap q ≫ (move R M).hom =
      (move S (Matrix.GeneralLinearGroup.map q.hom M)).hom ≫ ambientMap q := by
  apply (cancel_mono (spaceIso R).hom).mp
  simp only [move, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, spaceIso_map, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, spaceIso_map, Category.assoc]
  exact congrArg (fun u => (spaceIso S).hom ≫ u)
    (projectiveSpaceMatrixToAut_hom_comp_projectiveSpaceOverRingMap R 3 S q.hom M).symm

theorem no_lift_move {R S : CommRingCat} (q : R ⟶ S) (M : Matrix.GeneralLinearGroup (Fin 4) R)
    {T : Scheme} (i : T ⟶ P3 S) (h : ¬ HasFlatEmbeddedLift i q) :
    ¬ HasFlatEmbeddedLift (i ≫ (move S (Matrix.GeneralLinearGroup.map q.hom M)).hom) q :=
  no_lift_translate h _ (move R M) (move_base R M) (move_map q M)

#print axioms no_lift_move
#print axioms move_map
end HartshorneC.OddGrid
