module

public import HartshorneC.FullSurface
public import HartshorneC.PinchLineSpecialUnionBaseChange
public import HartshorneC.PinchExtendFactor
public import HartshorneC.PinchExtendDifference

/-! Base change of the complete labelled surface, its two divisors and their difference. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC.Full.LabelledSurface

attribute [local instance] MvPolynomial.gradedAlgebra

section Components

variable {σ : Shape} {d : ℕ} {k : Type} [Field k] {D : Configuration σ k} {q : grading k d}
  (F : LabelledSurface D q)

/-- The first family of the labelled surface, as the subscheme of the
product of its line ideals. -/
def leftLineComponents :
    LineComponents (projectiveHypersurfaceι q)
      (productLineIdeal fun a : σ.Left => F.line (.inl a))
      (D.leftUnitMinor (RingHom.id k)) := by
  letI (a : σ.Left) : IsClosedImmersion (F.line (.inl a)) := F.closed (.inl a)
  exact LineComponents.of_eq_product _ _ _ (fun a => F.hom (.inl a)) F.leftDisjoint _ rfl

/-- The second family of the labelled surface, as the subscheme of the
product of its line ideals. -/
def rightLineComponents :
    LineComponents (projectiveHypersurfaceι q)
      (productLineIdeal fun b : σ.Right => F.line (.inr b))
      (D.rightUnitMinor (RingHom.id k)) := by
  letI (b : σ.Right) : IsClosedImmersion (F.line (.inr b)) := F.closed (.inr b)
  exact LineComponents.of_eq_product _ _ _ (fun b => F.hom (.inr b)) F.rightDisjoint _ rfl

end Components

section ComponentsBaseChange

variable {σ : Shape} {d : ℕ} {k K : Type} [Field k] [Field K]
  {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)
  (η : k →+* K) {T : Scheme} {g₀ : T ⟶ polynomialP3 (.of K)} [IsClosedImmersion g₀]
  {u : T ⟶ projectiveHypersurface q} (h : IsPullback u g₀ (projectiveHypersurfaceι q) (modRed η))

/-- The left labelled components of the base-changed special divisor. -/
def leftLineComponents_baseChange :
    LineComponents g₀
      ((productLineIdeal fun a : σ.Left => F.line (.inl a)).comap u)
      (D.leftUnitMinor η) := by
  letI (a : σ.Left) : IsClosedImmersion (F.line (.inl a)) := F.closed (.inl a)
  exact LineComponents.of_projective_baseChange η h (D.leftUnitMinor (RingHom.id k))
    (D.leftUnitMinor η) _ (fun a => F.hom (.inl a)) F.leftDisjoint

/-- The right labelled components of the base-changed special divisor. -/
def rightLineComponents_baseChange :
    LineComponents g₀
      ((productLineIdeal fun b : σ.Right => F.line (.inr b)).comap u)
      (D.rightUnitMinor η) := by
  letI (b : σ.Right) : IsClosedImmersion (F.line (.inr b)) := F.closed (.inr b)
  exact LineComponents.of_projective_baseChange η h (D.rightUnitMinor (RingHom.id k))
    (D.rightUnitMinor η) _ (fun b => F.hom (.inr b)) F.rightDisjoint

end ComponentsBaseChange

section ExtendSurface

variable {σ : Shape} {d : ℕ} {k K : Type} [Field k] [Field K]
  {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)
  (η : k →+* K)

variable {a : grading K d} {g : projectiveHypersurface a ⟶ projectiveHypersurface q}
  (h : IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed η))

include h in
/-- The factorization of a mapped line through the base-changed hypersurface. -/
theorem exists_line_baseExtend (l : σ.LineLabel)
    (Q : ((D.baseExtend η).lineByLabel l).UnitMinor) :
    ∃ j : polynomialP1 (.of K) ⟶ projectiveHypersurface a,
      @IsPullback Scheme _ (polynomialP1 (.of K)) (projectiveHypersurface a)
        (polynomialP1 (.of k)) (projectiveHypersurface q) j (projModelMap 1 η) g (F.line l) ∧
      j ≫ projectiveHypersurfaceι a = Q.embedding :=
  @LineFrame.UnitMinor.exists_lineFactor_baseChange k K _ _ η
    (D.lineByLabel l) (D.pivot l) ((D.baseExtend η).lineByLabel l) Q (D.baseExtend_line η l)
    _ _ _ _ _ h (F.line l) (F.hom l)

variable (ha : (a : Poly K) ≠ 0)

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
  have hspec : Surjective (Spec.map (CommRingCat.ofHom η)) := by
    constructor
    intro x
    exact ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩
  have hg : Surjective g :=
    MorphismProperty.of_isPullback (P := @Surjective) hbase.flip hspec
  obtain ⟨z, -⟩ := g.surjective (Nonempty.some F.surface.nonempty)
  exact ⟨ha, ⟨z⟩,
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 2) hbase F.surface.smooth, hc⟩

/-- The marked projective hypersurface after extending the coefficient field. -/
def baseExtend : LabelledSurface (D.baseExtend η) a := (F.arrangement_baseExtend η h ha).labelled.some

/-- Every labelled line in the extension is the pullback of its original line. -/
theorem line_baseExtend_isPullback (l : σ.LineLabel) :
    IsPullback ((F.baseExtend η h ha).line l) (projModelMap 1 η) g (F.line l) := by
  let Q := (D.baseExtend η).pivot l
  obtain ⟨j, hj, hjQ⟩ := F.exists_line_baseExtend η h l Q
  have he : (F.baseExtend η h ha).line l = j :=
    (cancel_mono (projectiveHypersurfaceι a)).mp (((F.baseExtend η h ha).hom l).trans hjQ.symm)
  exact he.symm ▸ hj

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

end ExtendSurface

section Twist

variable {σ : Shape} {d : ℕ} {k K : Type} [Field k] [Field K]
  {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)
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

end Twist

#print axioms baseExtend_leftComponents
#print axioms baseExtend_rightComponents
#print axioms differenceTwist_baseExtendIso

end HartshorneC.Full.LabelledSurface
