module

public import HartshorneC.PinchLineSpecialUnionBaseChange

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ProjectiveCohomology

namespace HartshorneC.LineFrame.UnitMinor

/-- A line factoring through an embedded scheme still factors through its
coefficient base change. The new factorization is itself Cartesian. -/
theorem exists_lineFactor_baseChange {k K : Type} [Field k] [Field K]
    (η : k →+* K) {A : LineFrame k} (P : A.UnitMinor)
    {B : LineFrame K} (Q : B.UnitMinor) (hB : B = A.map η)
    {S T : Scheme} {i : S ⟶ polynomialP3 (.of k)} {i' : T ⟶ polynomialP3 (.of K)}
    {g : T ⟶ S} (h : IsPullback g i' i (modRed η))
    (l : polynomialP1 (.of k) ⟶ S) (hl : l ≫ i = P.embedding) :
    ∃ j : polynomialP1 (.of K) ⟶ T,
      IsPullback j (projModelMap 1 η) g l ∧ j ≫ i' = Q.embedding := by
  subst B
  have hw : (projModelMap 1 η ≫ l) ≫ i = Q.embedding ≫ modRed η := by
    rw [Category.assoc, hl]
    exact P.embedding_baseChange_commutes η Q
  let j := h.lift (projModelMap 1 η ≫ l) Q.embedding hw
  have hj : j ≫ i' = Q.embedding := h.lift_snd _ _ _
  have jg : j ≫ g = projModelMap 1 η ≫ l := h.lift_fst _ _ _
  have hline := P.embedding_baseChange_cartesian η Q
  rw [← hj, ← hl] at hline
  exact ⟨j, (hline.of_bot jg.symm h).flip, hj⟩

end HartshorneC.LineFrame.UnitMinor
