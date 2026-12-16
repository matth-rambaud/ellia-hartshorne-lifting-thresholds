module

public import HartshorneC.PinchExtendLine
public import HartshorneC.IncidenceCartier
public import HartshorneC.PinchSurfaceCartier

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ProjectiveCohomology

namespace HartshorneC.LabelledSurface

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} {k K : Type} [Field k] [Field K]
  {c : ZMod p →+* k} {D : Configuration c} {q : grading k d} (F : LabelledSurface D q)
  (η : k →+* K)

variable {a : grading K d} {g : projectiveHypersurface a ⟶ projectiveHypersurface q}
  (h : IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed η))
  (ha : (a : Poly K) ≠ 0)

include F h ha in
/-- Extending the coefficients preserves the smooth surface and all of
its labelled lines. -/
theorem arrangement_baseExtend : ArrangementSurface (D.baseExtend η) a := by
  have hbase := h.paste_vert (isPullback_projModelToSpec k K 3 η).flip
  have hc : ∀ l (Q : ((D.baseExtend η).lineByLabel l).UnitMinor),
      ∃ j : polynomialP1 (.of K) ⟶ projectiveHypersurface a,
        IsClosedImmersion j ∧ j ≫ projectiveHypersurfaceι a = Q.embedding := by
    intro l Q
    obtain ⟨j, hc, hq⟩ := F.exists_line_baseExtend η h l Q
    have := F.closed l
    exact ⟨j, MorphismProperty.of_isPullback (P := @IsClosedImmersion) hc.flip inferInstance, hq⟩
  let l : Configuration.LineLabel p := .inl none
  obtain ⟨j, -, -⟩ := hc l ((D.baseExtend η).pivot l)
  exact ⟨ha, (nonempty_polynomialP1 K).map j,
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 2) hbase F.surface.smooth, hc⟩

/-- The marked projective hypersurface after extending the coefficient field. -/
def baseExtend : LabelledSurface (D.baseExtend η) a := (F.arrangement_baseExtend η h ha).labelled.some

/-- Every labelled line in the extension is the pullback of its original line. -/
theorem line_baseExtend_isPullback (l : Configuration.LineLabel p) :
    IsPullback ((F.baseExtend η h ha).line l) (projModelMap 1 η) g (F.line l) := by
  let Q := (D.baseExtend η).pivot l
  obtain ⟨j, hj, hjQ⟩ := F.exists_line_baseExtend η h l Q
  have he : (F.baseExtend η h ha).line l = j :=
    (cancel_mono (projectiveHypersurfaceι a)).mp (((F.baseExtend η h ha).hom l).trans hjQ.symm)
  exact he.symm ▸ hj

variable [NeZero p]

theorem leftIdeal_baseExtend : (F.baseExtend η h ha).leftIdeal = F.leftIdeal.comap g := by
  rw [leftIdeal, leftIdeal, comap_productLineIdeal, productLineIdeal]
  apply Finset.prod_congr rfl
  intro l _
  have := F.closed (.inl l)
  exact cartier_ker_eq_comap (F.line_baseExtend_isPullback η h ha (.inl l))

theorem rightIdeal_baseExtend : (F.baseExtend η h ha).rightIdeal = F.rightIdeal.comap g := by
  rw [rightIdeal, rightIdeal, comap_productLineIdeal, productLineIdeal]
  apply Finset.prod_congr rfl
  intro l _
  have := F.closed (.inr l)
  exact cartier_ker_eq_comap (F.line_baseExtend_isPullback η h ha (.inr l))

/-- The components of the extended left divisor carry the original
configuration's labels and its mapped coordinates. -/
def baseExtend_leftComponents :
    LineComponents (projectiveHypersurfaceι a) (F.baseExtend η h ha).leftIdeal (D.leftUnitMinor η) :=
  (F.leftIdeal_baseExtend η h ha).symm ▸ F.leftLineComponents_baseChange η h

/-- The components of the extended right divisor carry the original
configuration's labels and its mapped coordinates. -/
def baseExtend_rightComponents :
    LineComponents (projectiveHypersurfaceι a) (F.baseExtend η h ha).rightIdeal (D.rightUnitMinor η) :=
  (F.rightIdeal_baseExtend η h ha).symm ▸ F.rightLineComponents_baseChange η h

#print axioms baseExtend_leftComponents
#print axioms baseExtend_rightComponents

end HartshorneC.LabelledSurface
