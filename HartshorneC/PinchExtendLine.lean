module

public import HartshorneC.PinchExtendFactor

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ProjectiveCohomology

namespace HartshorneC.LabelledSurface

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} {k K : Type} [Field k] [Field K]
  {c : ZMod p →+* k} {D : Configuration c} {q : grading k d} (F : LabelledSurface D q)
  (η : k →+* K)

variable {a : grading K d} {g : projectiveHypersurface a ⟶ projectiveHypersurface q}
  (h : IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed η))

include h in
/-- The factorization of a mapped line through the base-changed hypersurface. -/
theorem exists_line_baseExtend (l : Configuration.LineLabel p)
    (Q : ((D.baseExtend η).lineByLabel l).UnitMinor) :
    ∃ j : polynomialP1 (.of K) ⟶ projectiveHypersurface a,
      @IsPullback Scheme _ (polynomialP1 (.of K)) (projectiveHypersurface a)
        (polynomialP1 (.of k)) (projectiveHypersurface q) j (projModelMap 1 η) g (F.line l) ∧
      j ≫ projectiveHypersurfaceι a = Q.embedding :=
  @LineFrame.UnitMinor.exists_lineFactor_baseChange k K _ _ η
    (D.lineByLabel l) (D.pivot l) ((D.baseExtend η).lineByLabel l) Q (D.baseExtend_line η l)
    _ _ _ _ _ h (F.line l) (F.hom l)

#print axioms exists_line_baseExtend

end HartshorneC.LabelledSurface
