module

public import HartshorneC.PinchBranchPullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HartshorneC.Configuration HartshorneC.BranchSheaf Stacks.Divisors

namespace HartshorneC

universe u

private theorem stalk_product_eq_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk (I * J) x = IdealSheafData.stalk I x * IdealSheafData.stalk J x := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  rw [IdealSheafData.stalk_eq_map_germ _ x U hx, IdealSheafData.stalk_eq_map_germ I x U hx,
    IdealSheafData.stalk_eq_map_germ J x U hx,
    show (I * J).ideal U = I.ideal U * J.ideal U from rfl, Ideal.map_mul]

namespace LabelledSurface

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)

/-- At the nodes this is the intersection of two regular parameters, and
off the nodes one of the two ideals is the unit ideal. -/
theorem unionIdeal_stalk_eq_inf (x : projectiveHypersurface q) :
    IdealSheafData.stalk F.unionIdeal x =
      IdealSheafData.stalk F.leftIdeal x ⊓ IdealSheafData.stalk F.rightIdeal x := by
  rw [unionIdeal, stalk_product_eq_mul]
  by_cases hx : ∃ n, F.nodeStalkPoint n = x
  · obtain ⟨n, rfl⟩ := hx
    let x := F.nodeStalkPoint n
    let f := surfaceMap q
    have := F.surface.smooth
    have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
    have := (isRegular_of_smooth_over_field f).isRegularLocalRing_stalk x
    have hd : ringKrullDim ((projectiveHypersurface q).presheaf.stalk x) = 2 :=
      (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x
        (F.node_isClosed n)).symm.trans (smooth_local_dimension 2 f x)
    obtain ⟨a, _, ha⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor
      F.leftIdeal F.leftIdeal_cartier x
    obtain ⟨b, _, hb⟩ := exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor
      F.rightIdeal F.rightIdeal_cartier x
    have hsum : Ideal.span {a} ⊔ Ideal.span {b} =
        IsLocalRing.maximalIdeal ((projectiveHypersurface q).presheaf.stalk x) := by
      rw [← ha, ← hb]
      exact F.product_line_ideals_stalk_sup_eq_maximalIdeal n
    have hreg := isRegular_pair_of_maximalIdeal_eq hd hsum
    change IdealSheafData.stalk F.leftIdeal x * IdealSheafData.stalk F.rightIdeal x = _
    rw [ha, hb]
    refine le_antisymm (le_inf Ideal.mul_le_left Ideal.mul_le_right) ?_
    intro z hz
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz.2
    have hdiv : a ∣ b * r := hr ▸ Ideal.mem_span_singleton.mp hz.1
    obtain ⟨s, hs⟩ := isRegular_pair_dvd_cancel hreg r hdiv
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
    exact ⟨s, by rw [hr, hs]; ring⟩
  · have hOff : x ∉ Set.range (fun n : NodeLabel ι =>
        (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k)) := by
      rintro ⟨n, hn⟩
      exact hx ⟨n, (F.nodeStalkPoint_eq_left n).trans hn⟩
    rcases F.product_line_ideals_stalk_eq_top_off_nodes x hOff with h | h
    · rw [show IdealSheafData.stalk F.leftIdeal x = ⊤ from h, Ideal.top_mul, top_inf_eq]
    · rw [show IdealSheafData.stalk F.rightIdeal x = ⊤ from h, Ideal.mul_top, inf_top_eq]

/-- The scheme-theoretic union has the product ideal. -/
theorem unionIdeal_eq_inf : F.unionIdeal = F.leftIdeal ⊓ F.rightIdeal := by
  apply le_antisymm
  · intro U
    exact le_inf Ideal.mul_le_left Ideal.mul_le_right
  · intro U t ht
    let I := F.unionIdeal
    let j := I.subschemeι
    change t ∈ I.ideal U
    rw [← I.ker_subschemeι_app U]
    change j.app U.val t = 0
    apply TopCat.Presheaf.section_ext I.subscheme.sheaf
    intro x hx
    rw [map_zero]
    change (I.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) x hx).hom ((j.app U.val).hom t) = 0
    rw [← j.germ_stalkMap_apply U.val x hx t]
    change (I.subschemeι.stalkMap x).hom ((projectiveHypersurface q).presheaf.germ U.val
      (j x) hx t) = 0
    rw [← RingHom.mem_ker, ← stalkIdeal_ker_eq_ker_stalkMap I.subschemeι x,
      Scheme.IdealSheafData.ker_subschemeι, F.unionIdeal_stalk_eq_inf]
    change t ∈ F.leftIdeal.ideal U ⊓ F.rightIdeal.ideal U at ht
    rw [IdealSheafData.stalk_eq_map_germ F.leftIdeal (j x) U hx,
      IdealSheafData.stalk_eq_map_germ F.rightIdeal (j x) U hx]
    exact ⟨Ideal.mem_map_of_mem _ ht.1, Ideal.mem_map_of_mem _ ht.2⟩

/-- The intersection of the two branch line bundles in the doubled-union
twist is the line bundle of the union. -/
def doubleUnionBranchPullbackIso :
    pullback (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal)
      (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal) ≅ F.unionTwist :=
  twistedBranchPullbackIsoInvertibleSheaf F.leftIdeal F.rightIdeal F.leftIdeal_cartier
    F.rightIdeal_cartier F.unionIdeal_stalk_eq_inf

#print axioms unionIdeal_eq_inf
#print axioms doubleUnionBranchPullbackIso

end LabelledSurface

end HartshorneC
