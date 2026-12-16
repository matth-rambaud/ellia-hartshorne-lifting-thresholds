module

public import HartshorneC.PinchExtendSurface
public import HartshorneC.PinchExtendDifference

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

namespace LabelledSurface

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} [NeZero p] {k K : Type} [Field k] [Field K]
  {c : ZMod p →+* k} {D : Configuration c} {q : grading k d} (F : LabelledSurface D q)
  (η : k →+* K)

/-- The pullback of the difference of the two marked divisors is the
difference twist of the two divisors of the extended arrangement. -/
def differenceTwist_baseExtendIso {a : grading K d} {g : projectiveHypersurface a ⟶ projectiveHypersurface q}
    (h : IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed η))
    (ha : (a : Poly K) ≠ 0) :
    (Scheme.Modules.pullback g).obj (differenceTwist F.leftIdeal F.rightIdeal) ≅
      differenceTwist (F.baseExtend η h ha).leftIdeal (F.baseExtend η h ha).rightIdeal := by
  have hbase := h.paste_vert (isPullback_projModelToSpec k K 3 η).flip
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hbase.flip (flat_specMap_fieldExtension η)
  exact differenceTwist_flatPullbackIso g _ _ F.leftIdeal_cartier ≪≫
    eqToIso (congrArg₂ differenceTwist
      (F.leftIdeal_baseExtend η h ha).symm (F.rightIdeal_baseExtend η h ha).symm)

#print axioms differenceTwist_baseExtendIso

end LabelledSurface
end HartshorneC
