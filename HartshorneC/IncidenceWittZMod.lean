module

public import HartshorneC.BaseChange
public import HartshorneC.DivisorWittProjectiveBase
public import HartshorneC.ProjectiveModel
public import Mathlib.RingTheory.WittVector.Compare
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

/-! Transport of the first Witt embedded lift to the project's statement
over the prime field and the ring of integers modulo four. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjBaseChange Stacks.ProjectiveCohomology

namespace HartshorneC.WittCurve

set_option backward.isDefEq.respectTransparency false

private theorem wittProjectiveMap_eq_projModelMap
    {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    wittProjectiveMap f = projModelMap 3 f := by
  rw [wittProjectiveMap, ← Category.assoc,
    ← projModelMap_comp_polynomialComparison_iso_inv A B 3 f, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem wittProjectiveStructure_eq_projModelToSpec
    (A : Type) [CommRing A] :
    wittProjectiveStructure A = projModelToSpec A 3 :=
  projToSpecCoeff_eq_projModelToSpec A 3

private theorem zmod_four_residue_comp_witt_equiv (red : ZMod 4 →+* ZMod 2) :
    red.comp (TruncatedWittVector.zmodEquivTrunc 2 2).symm.toRingHom =
      wittTwoReduction (ZMod 2) := by
  let e := TruncatedWittVector.zmodEquivTrunc 2 2
  have he : (wittTwoReduction (ZMod 2)).comp e.toRingHom = red := Subsingleton.elim _ _
  apply RingHom.ext
  intro x
  have hx := congrArg (fun f : ZMod 4 →+* ZMod 2 => f (e.symm x)) he
  change wittTwoReduction (ZMod 2) (e (e.symm x)) = red (e.symm x) at hx
  exact hx.symm.trans (congrArg (wittTwoReduction (ZMod 2)) (e.apply_symm_apply x))

/-- A flat embedded Witt lift in polynomial projective space is an
embedded lift over `ZMod 4` in the projective space of the statement. -/
theorem hasFlatEmbeddedLift_zmod_four_of_witt_lift
    {X Y : Scheme} (j : X ⟶ P3 (.of (ZMod 2))) (red : ZMod 4 →+* ZMod 2)
    (m : Y ⟶ wittProjectiveSpace (FirstWitt (ZMod 2))) (s : X ⟶ Y)
    (hm : IsClosedImmersion m) (hflat : Flat (m ≫ wittProjectiveStructure (FirstWitt (ZMod 2))))
    (hcart : IsPullback (j ≫ (projectiveModelIso (.of (ZMod 2))).hom) s
      (wittProjectiveMap (wittTwoReduction (ZMod 2))) m) :
    HasFlatEmbeddedLift j (CommRingCat.ofHom red) := by
  let A := CommRingCat.of (FirstWitt (ZMod 2))
  let redW := CommRingCat.ofHom (wittTwoReduction (ZMod 2))
  let n := m ≫ (projectiveModelIso A).inv
  let : IsClosedImmersion m := hm
  have hn : IsClosedImmersion n := inferInstanceAs (IsClosedImmersion (m ≫ (projectiveModelIso A).inv))
  have hflat' : Flat (n ≫ structureMap A) := by
    change Flat ((m ≫ (projectiveModelIso A).inv) ≫ structureMap A)
    rw [Category.assoc, projectiveModelIso_inv_structure, ← wittProjectiveStructure_eq_projModelToSpec]
    exact hflat
  have hnat : wittProjectiveMap (wittTwoReduction (ZMod 2)) ≫ (projectiveModelIso A).inv =
      (projectiveModelIso (.of (ZMod 2))).inv ≫ ambientMap redW :=
    (congrArg (· ≫ (projectiveModelIso A).inv) (wittProjectiveMap_eq_projModelMap
      (wittTwoReduction (ZMod 2)))).trans (projectiveModelIso_inv_naturality redW)
  have hpb : IsPullback s j n (ambientMap redW) := by
    have h := hcart.flip.paste_vert (IsPullback.of_vert_isIso ⟨hnat⟩)
    simpa only [n, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  have hW : HasFlatEmbeddedLift j redW := ⟨Y, n, s, hn, hflat', hpb⟩
  apply hW.restrict (CommRingCat.ofHom (TruncatedWittVector.zmodEquivTrunc 2 2).symm.toRingHom)
  rw [← CommRingCat.ofHom_comp, zmod_four_residue_comp_witt_equiv]

/-- Embedded Witt lifting for smooth embeddings of a scheme gives the
corresponding existence result for every map from `ZMod 4` to `ZMod 2`. -/
theorem hasFlatEmbeddedLift_zmod_four_of_witt {X : Scheme}
    (lift : ∀ (j : X ⟶ wittProjectiveSpace (ZMod 2))
      [IsClosedImmersion j] [SmoothOfRelativeDimension 1 (j ≫ wittProjectiveStructure (ZMod 2))],
      ∃ (Y : Scheme) (m : Y ⟶ wittProjectiveSpace (FirstWitt (ZMod 2))) (s : X ⟶ Y),
        IsClosedImmersion m ∧ Flat (m ≫ wittProjectiveStructure (FirstWitt (ZMod 2))) ∧
        IsPullback j s (wittProjectiveMap (wittTwoReduction (ZMod 2))) m)
    (j : X ⟶ P3 (.of (ZMod 2))) [IsClosedImmersion j]
    [SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod 2)))]
    (red : ZMod 4 →+* ZMod 2) :
    HasFlatEmbeddedLift j (CommRingCat.ofHom red) := by
  let a := projectiveModelIso (.of (ZMod 2))
  let J := j ≫ a.hom
  let : IsClosedImmersion J := inferInstanceAs (IsClosedImmersion (j ≫ a.hom))
  let : SmoothOfRelativeDimension 1 (J ≫ wittProjectiveStructure (ZMod 2)) := by
    change SmoothOfRelativeDimension 1 ((j ≫ a.hom) ≫ wittProjectiveStructure (ZMod 2))
    rw [Category.assoc, wittProjectiveStructure_eq_projModelToSpec, projectiveModelIso_hom_structure]
    infer_instance
  obtain ⟨Y, m, s, hm, hflat, hcart⟩ := lift J
  exact hasFlatEmbeddedLift_zmod_four_of_witt_lift j red m s hm hflat hcart

#print axioms hasFlatEmbeddedLift_zmod_four_of_witt_lift
#print axioms hasFlatEmbeddedLift_zmod_four_of_witt

end HartshorneC.WittCurve
