module

public import HartshorneC.IncidenceCartierFrameTensor
public import HartshorneC.IncidenceCartierFrameResidue

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors

namespace HartshorneC.BranchSheaf

universe u

variable {X : Scheme.{u}} (M : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M]

theorem twistedBranchInclusion_mono (I : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I) :
    Mono (twistedBranchInclusion M I) := by
  apply (AlgebraicGeometry.SheafOfModules.mono_iff_injective_stalkMap (O := X.ringCatSheaf)
    (twistedBranchInclusion M I)).mpr
  intro p
  obtain ⟨e⟩ := nonempty_invertibleStalkFrame M p
  obtain ⟨a, ha, hg⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor I hI p
  obtain ⟨E, hE⟩ := exists_twistedBranchStalk_frame p M I e ha hg
  have h : Function.Injective (E.hom ≫ koszulCoefficient a) :=
    ha.left.comp (ConcreteCategory.bijective_of_isIso E.hom).injective
  rw [← hE] at h
  intro s t hst
  apply h
  exact congrArg (twistedBranchAmbientFrame p M e).hom hst

theorem twistedBranchInclusion_stalk_isIso_of_eq_top
    (I : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I) (p : X)
    (hp : IdealSheafData.stalk I p = ⊤) :
    IsIso ((stalkFunctor X p).map (twistedBranchInclusion M I)) := by
  obtain ⟨e⟩ := nonempty_invertibleStalkFrame M p
  obtain ⟨a, ha, hg⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor I hI p
  obtain ⟨E, hE⟩ := exists_twistedBranchStalk_frame p M I e ha hg
  have haUnit : IsUnit a := Ideal.span_singleton_eq_top.mp (hg.symm.trans hp)
  let eMul : X.presheaf.stalk p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p :=
    LinearEquiv.ofBijective (koszulCoefficient a).hom
      ⟨ha.left, fun z => ⟨↑haUnit.unit⁻¹ * z, by
        change a * (↑haUnit.unit⁻¹ * z) = z
        rw [← mul_assoc, show a * ↑haUnit.unit⁻¹ = 1 from haUnit.unit.val_inv, one_mul]⟩⟩
  have : IsIso (koszulCoefficient a) := inferInstanceAs (IsIso eMul.toModuleIso.hom)
  have : IsIso ((stalkFunctor X p).map (twistedBranchInclusion M I) ≫
      (twistedBranchAmbientFrame p M e).hom) := by
    rw [hE]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (twistedBranchAmbientFrame p M e).hom

end HartshorneC.BranchSheaf

namespace HartshorneC.LabelledSurface

open HartshorneC.Configuration BranchSheaf

variable {p d : ℕ} {k : Type} [Field k] {ι : ZMod p →+* k} {D : Configuration ι}
  {q : grading k d} (F : LabelledSurface D q)

def nodeSection (n : NodeLabel ι) : Spec (.of k) ⟶ projectiveHypersurface q :=
  F.t n ≫ F.line (.inr n.1.2)

abbrev nodeStalkPoint (n : NodeLabel ι) : projectiveHypersurface q :=
  F.nodeSection n (IsLocalRing.closedPoint k)

theorem nodeSection_structure (n : NodeLabel ι) : F.nodeSection n ≫ surfaceMap q = 𝟙 _ := by
  change (F.t n ≫ F.line (.inr n.1.2)) ≫ surfaceMap q = _
  rw [← (F.nodeCart n).w, Category.assoc]
  exact F.rational n

theorem nodeStalkPoint_eq_left (n : NodeLabel ι) :
    F.nodeStalkPoint n = (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k) :=
  congrArg (fun m : Spec (.of k) ⟶ projectiveHypersurface q => m (IsLocalRing.closedPoint k))
    (F.nodeCart n).w.symm

variable [NeZero p] (M : (projectiveHypersurface q).Modules)
  [SheafOfModules.IsInvertible (projectiveHypersurface q).presheaf
    (projectiveHypersurface q).ringCatSheaf.property M]

/-- Local frames of the two actual twisted Cartier ideal inclusions on a
labelled surface. These are the data consumed by the sheaf node criterion. -/
theorem nonempty_cartierFramedNode (n : NodeLabel ι) :
    Nonempty (FramedNode (surfaceMap q) (twistedBranchInclusion M F.leftIdeal)
      (twistedBranchInclusion M F.rightIdeal) (F.nodeStalkPoint n)) := by
  let x := F.nodeStalkPoint n
  let f := surfaceMap q
  have hSmooth := F.surface.smooth
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have hReg := (isRegular_of_smooth_over_field f).isRegularLocalRing_stalk x
  have hd : ringKrullDim ((projectiveHypersurface q).presheaf.stalk x) = 2 :=
    (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x
      (F.node_isClosed n)).symm.trans (smooth_local_dimension 2 f x)
  obtain ⟨e⟩ := nonempty_invertibleStalkFrame M x
  obtain ⟨a, ha, hAg⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor
    F.leftIdeal F.leftIdeal_cartier x
  obtain ⟨b, hb, hBg⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor
    F.rightIdeal F.rightIdeal_cartier x
  obtain ⟨eA, hA⟩ := exists_twistedBranchStalk_frame x M F.leftIdeal e ha hAg
  obtain ⟨eB, hB⟩ := exists_twistedBranchStalk_frame x M F.rightIdeal e hb hBg
  have hsum : Ideal.span {a} ⊔ Ideal.span {b} =
      IsLocalRing.maximalIdeal ((projectiveHypersurface q).presheaf.stalk x) := by
    rw [← hAg, ← hBg]
    exact F.product_line_ideals_stalk_sup_eq_maximalIdeal n
  let residue := (Scheme.stalkClosedPointTo (F.nodeSection n)).hom
  refine ⟨⟨a, b, eA, eB, twistedBranchAmbientFrame x M e, hA, hB, ha.left,
    (ha.mul hb).left, isRegular_pair_dvd_cancel (isRegular_pair_of_maximalIdeal_eq hd hsum),
    residue, rational_stalkClosedPointTo_onBase f _ (F.nodeSection_structure n), ?_⟩⟩
  rw [ker_rational_stalkClosedPointTo, ← hsum, ← Ideal.span_union, Set.singleton_union]

def cartierFramedNode (n : NodeLabel ι) :
    FramedNode (surfaceMap q) (twistedBranchInclusion M F.leftIdeal)
      (twistedBranchInclusion M F.rightIdeal) (F.nodeStalkPoint n) :=
  (F.nonempty_cartierFramedNode M n).some

/-- Off the labelled crossings at least one twisted branch inclusion is
an isomorphism on the stalk. -/
theorem cartierBranch_stalk_isIso_off_nodes (x : projectiveHypersurface q)
    (hx : ¬ ∃ n, F.nodeStalkPoint n = x) :
    IsIso ((stalkFunctor _ x).map (twistedBranchInclusion M F.leftIdeal)) ∨
      IsIso ((stalkFunctor _ x).map (twistedBranchInclusion M F.rightIdeal)) := by
  have hOff : x ∉ Set.range (fun n : NodeLabel ι =>
      (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k)) := by
    rintro ⟨n, hn⟩
    exact hx ⟨n, (F.nodeStalkPoint_eq_left n).trans hn⟩
  exact (F.product_line_ideals_stalk_eq_top_off_nodes x hOff).imp
    (twistedBranchInclusion_stalk_isIso_of_eq_top M F.leftIdeal F.leftIdeal_cartier x)
    (twistedBranchInclusion_stalk_isIso_of_eq_top M F.rightIdeal F.rightIdeal_cartier x)

end HartshorneC.LabelledSurface
