module

public import HartshorneC.OddBaseReduction

/-! A flat embedded lift gives a section on the image of the original curve.
The section only refers to the given immersion and the ambient reduction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.OddSplit

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem closed_specialization {R k : CommRingCat} {q : R ⟶ k}
    (hq : Function.Surjective q.hom) :
    IsClosedImmersion (ambientMap q) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (ambientMap_cartesian q).flip
    (IsClosedImmersion.spec_of_surjective _ hq)

theorem section_of_flat_embedded_lift {R k : CommRingCat} {q : R ⟶ k}
    (hq : Function.Surjective q.hom) [IsClosedImmersion (ambientMap q)]
    {C : Scheme} (i : C ⟶ P3 k) (h : HasFlatEmbeddedLift i q) :
    ∃ σ : closedConormal i.ker.subschemeι ⟶
        closedConormal (i.ker.subschemeι ≫ ambientMap q),
      σ ≫ intrinsicConormalReduction (ambientMap q) i.ker = 𝟙 _ := by
  obtain ⟨Z, j, u, hj, hjflat, hp⟩ := h
  have he : j.ker.subschemeι = inv j.toImage ≫ j := by
    apply (cancel_epi j.toImage).mp
    simp
  have : Flat (j.ker.subschemeι ≫ structureMap R) := by
    rw [he, Category.assoc]
    infer_instance
  rw [cartier_ker_eq_comap hp.flip]
  exact intrinsic_section_of_flat_specialization (ambientMap_cartesian q) hq j.ker

#print axioms section_of_flat_embedded_lift

end HartshorneC.OddSplit
