module

public import HartshorneC.ProjectiveModel

/-! Invariance of the obstruction under liftable coordinate changes. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HartshorneC

theorem HasFlatEmbeddedLift.change_coordinates {R k : CommRingCat} {C : Scheme}
    {i : C ⟶ P3 k} {q : R ⟶ k} (h : HasFlatEmbeddedLift i q)
    (a : P3 k ≅ P3 k) (b : P3 R ≅ P3 R)
    (hb : b.hom ≫ structureMap R = structureMap R)
    (hc : ambientMap q ≫ b.hom = a.hom ≫ ambientMap q) :
    HasFlatEmbeddedLift (i ≫ a.hom) q := by
  obtain ⟨Z,j,u,hj,hflat,hpb⟩ := h
  have sq : IsPullback (ambientMap q) a.hom b.hom (ambientMap q) :=
    IsPullback.of_vert_isIso ⟨hc⟩
  exact ⟨Z, j ≫ b.hom, u, inferInstance, by rwa [Category.assoc, hb], hpb.paste_vert sq⟩

theorem no_lift_translate {R k : CommRingCat} {C : Scheme}
    {i : C ⟶ P3 k} {q : R ⟶ k} (h : ¬ HasFlatEmbeddedLift i q)
    (a : P3 k ≅ P3 k) (b : P3 R ≅ P3 R)
    (hb : b.hom ≫ structureMap R = structureMap R)
    (hc : ambientMap q ≫ b.hom = a.hom ≫ ambientMap q) :
    ¬ HasFlatEmbeddedLift (i ≫ a.hom) q := by
  intro hl
  have hbi : b.inv ≫ structureMap R = structureMap R := by
    apply (cancel_epi b.hom).mp
    simp [hb]
  have hci : ambientMap q ≫ b.inv = a.inv ≫ ambientMap q := by
    apply (cancel_mono b.hom).mp
    simp [hc]
  exact h (by simpa using hl.change_coordinates a.symm b.symm hbi hci)

#print axioms no_lift_translate
end HartshorneC
