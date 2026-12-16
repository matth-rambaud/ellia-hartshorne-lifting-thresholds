module

public import HartshorneC.FullSurface
public import HartshorneC.IncidenceCartierRecover
public import HartshorneC.IncidenceCartierTransverse
public import HartshorneC.PinchBranchSurface

/-! The local node algebra and ratio induction for general labelled two-family surfaces. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open HartshorneC.BranchSheaf HartshorneC.Ratios Stacks.Duality Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC.Full

universe u

private theorem stalk_product_eq_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk (I * J) x = IdealSheafData.stalk I x * IdealSheafData.stalk J x := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  rw [IdealSheafData.stalk_eq_map_germ _ x U hx, IdealSheafData.stalk_eq_map_germ I x U hx,
    IdealSheafData.stalk_eq_map_germ J x U hx,
    show (I * J).ideal U = I.ideal U * J.ideal U from rfl, Ideal.map_mul]

namespace LabelledSurface

section Support

variable {σ : Shape} {d : ℕ} {k : Type} [Field k] {D : Configuration σ k}
  {q : grading k d} (S : LabelledSurface D q)

/-- At a labelled node, the products of the line ideals in the two
families generate the maximal ideal of the surface stalk. -/
theorem product_line_ideals_stalk_sup_eq_maximalIdeal (n : σ.NodeLabel) :
    let c : Spec (.of k) := IsLocalRing.closedPoint k
    let x := S.line (.inr n.1.2) (S.t n c)
    IdealSheafData.stalk (∏ a : σ.Left, (S.line (.inl a)).ker) x ⊔
      IdealSheafData.stalk (∏ b : σ.Right, (S.line (.inr b)).ker) x =
      IsLocalRing.maximalIdeal ((projectiveHypersurface q).presheaf.stalk x) := by
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  let x := S.line (.inr n.1.2) (S.t n c)
  have hxL : x ∈ Set.range (S.line (.inl n.1.1)) :=
    ⟨S.s n c, congrArg (fun m : Spec (.of k) ⟶ projectiveHypersurface q => m c) (S.nodeCart n).w⟩
  have hxR : x ∈ Set.range (S.line (.inr n.1.2)) := ⟨S.t n c, rfl⟩
  have hL : IdealSheafData.stalk (∏ a : σ.Left, (S.line (.inl a)).ker) x =
      IdealSheafData.stalk (S.line (.inl n.1.1)).ker x :=
    stalkIdeal_prod_ker_eq_of_unique (fun a => S.line (.inl a)) (fun a => S.closed _)
      n.1.1 (fun _ ha hx => Set.disjoint_left.mp (S.leftDisjoint ha.symm) hxL hx)
  have hR : IdealSheafData.stalk (∏ b : σ.Right, (S.line (.inr b)).ker) x =
      IdealSheafData.stalk (S.line (.inr n.1.2)).ker x :=
    stalkIdeal_prod_ker_eq_of_unique (fun b => S.line (.inr b)) (fun b => S.closed _)
      n.1.2 (fun _ hb hx => Set.disjoint_left.mp (S.rightDisjoint hb.symm) hxR hx)
  dsimp only
  rw [hL, hR]
  have := S.closed (.inl n.1.1)
  have := S.closed (.inr n.1.2)
  exact node_stalk_ideals_sup_eq_maximalIdeal (S.nodeCart n)

/-- Away from the node set, one line family is absent on the stalk. -/
theorem product_line_ideals_stalk_eq_top_off_nodes (x : projectiveHypersurface q)
    (hx : x ∉ Set.range (fun n : σ.NodeLabel =>
      (S.s n ≫ S.line (.inl n.1.1)) (IsLocalRing.closedPoint k))) :
    IdealSheafData.stalk (∏ a : σ.Left, (S.line (.inl a)).ker) x = ⊤ ∨
      IdealSheafData.stalk (∏ b : σ.Right, (S.line (.inr b)).ker) x = ⊤ := by
  rw [← S.points.2] at hx
  by_cases h : x ∈ (⋃ a : σ.Left, Set.range (S.line (.inl a)))
  · right
    refine stalkIdeal_prod_ker_eq_top (fun b => S.line (.inr b)) (fun b => S.closed _) ?_
    exact fun b hb => hx ⟨h, Set.mem_iUnion_of_mem b hb⟩
  · left
    refine stalkIdeal_prod_ker_eq_top (fun a => S.line (.inl a)) (fun a => S.closed _) ?_
    exact fun a ha => h (Set.mem_iUnion_of_mem a ha)

end Support

section ClosedPoints

variable {σ : Shape} {d : ℕ} {k : Type} [Field k] {D : Configuration σ k}
  {q : grading k d} (F : LabelledSurface D q)

theorem node_isClosed (n : σ.NodeLabel) :
    let c : Spec (.of k) := IsLocalRing.closedPoint k
    let x := F.line (.inr n.1.2) (F.t n c)
    IsClosed ({x} : Set (projectiveHypersurface q)) := by
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  let g := F.t n ≫ F.line (.inr n.1.2)
  have := F.closed (.inl n.1.1)
  have := F.closed (.inr n.1.2)
  have : IsClosedImmersion (F.t n) :=
    MorphismProperty.of_isPullback (F.nodeCart n) inferInstance
  have : IsClosedImmersion g :=
    inferInstanceAs (IsClosedImmersion (F.t n ≫ F.line (.inr n.1.2)))
  change IsClosed ({g c} : Set (projectiveHypersurface q))
  have hr : Set.range g = {g c} := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y c]
      exact Set.mem_singleton _
    · intro hz
      exact ⟨c, hz.symm⟩
  rw [← hr]
  exact g.isClosedEmbedding.isClosed_range

/-- The two marked divisors have regular local parameters at each labelled
rational node. -/
theorem node_regular_parameters (n : σ.NodeLabel) :
    let c : Spec (.of k) := IsLocalRing.closedPoint k
    let x := F.line (.inr n.1.2) (F.t n c)
    let R := (projectiveHypersurface q).presheaf.stalk x
    ∃ a b : R,
      IdealSheafData.stalk F.leftIdeal x = Ideal.span {a} ∧
      IdealSheafData.stalk F.rightIdeal x = Ideal.span {b} ∧
      RingTheory.Sequence.IsRegular R [a, b] := by
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  let x := F.line (.inr n.1.2) (F.t n c)
  let f := surfaceMap q
  have hSmooth := F.surface.smooth
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have hR := (isRegular_of_smooth_over_field f).isRegularLocalRing_stalk x
  have hd : ringKrullDim ((projectiveHypersurface q).presheaf.stalk x) = 2 :=
    (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x
      (F.node_isClosed n)).symm.trans (smooth_local_dimension 2 f x)
  obtain ⟨a, ha⟩ := exists_stalk_generator_of_cartier F.leftIdeal F.leftIdeal_cartier x
  obtain ⟨b, hb⟩ := exists_stalk_generator_of_cartier F.rightIdeal F.rightIdeal_cartier x
  refine ⟨a, b, ha, hb, isRegular_pair_of_maximalIdeal_eq hd ?_⟩
  rw [← ha, ← hb]
  exact F.product_line_ideals_stalk_sup_eq_maximalIdeal n

end ClosedPoints

section Frames

variable {σ : Shape} {d : ℕ} {k : Type} [Field k] {D : Configuration σ k}
  {q : grading k d} (F : LabelledSurface D q)

def nodeSection (n : σ.NodeLabel) : Spec (.of k) ⟶ projectiveHypersurface q :=
  F.t n ≫ F.line (.inr n.1.2)

abbrev nodeStalkPoint (n : σ.NodeLabel) : projectiveHypersurface q :=
  F.nodeSection n (IsLocalRing.closedPoint k)

theorem nodeSection_structure (n : σ.NodeLabel) : F.nodeSection n ≫ surfaceMap q = 𝟙 _ := by
  change (F.t n ≫ F.line (.inr n.1.2)) ≫ surfaceMap q = _
  rw [← (F.nodeCart n).w, Category.assoc]
  exact F.rational n

theorem nodeStalkPoint_eq_left (n : σ.NodeLabel) :
    F.nodeStalkPoint n = (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k) :=
  congrArg (fun m : Spec (.of k) ⟶ projectiveHypersurface q => m (IsLocalRing.closedPoint k))
    (F.nodeCart n).w.symm

variable (M : (projectiveHypersurface q).Modules)
  [SheafOfModules.IsInvertible (projectiveHypersurface q).presheaf
    (projectiveHypersurface q).ringCatSheaf.property M]

/-- Local frames of the two actual twisted Cartier ideal inclusions on a
labelled surface. These are the data consumed by the sheaf node criterion. -/
theorem nonempty_cartierFramedNode (n : σ.NodeLabel) :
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

def cartierFramedNode (n : σ.NodeLabel) :
    FramedNode (surfaceMap q) (twistedBranchInclusion M F.leftIdeal)
      (twistedBranchInclusion M F.rightIdeal) (F.nodeStalkPoint n) :=
  (F.nonempty_cartierFramedNode M n).some

/-- Off the labelled crossings at least one twisted branch inclusion is
an isomorphism on the stalk. -/
theorem cartierBranch_stalk_isIso_off_nodes (x : projectiveHypersurface q)
    (hx : ¬ ∃ n, F.nodeStalkPoint n = x) :
    IsIso ((stalkFunctor _ x).map (twistedBranchInclusion M F.leftIdeal)) ∨
      IsIso ((stalkFunctor _ x).map (twistedBranchInclusion M F.rightIdeal)) := by
  have hOff : x ∉ Set.range (fun n : σ.NodeLabel =>
      (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k)) := by
    rintro ⟨n, hn⟩
    exact hx ⟨n, (F.nodeStalkPoint_eq_left n).trans hn⟩
  exact (F.product_line_ideals_stalk_eq_top_off_nodes x hOff).imp
    (twistedBranchInclusion_stalk_isIso_of_eq_top M F.leftIdeal F.leftIdeal_cartier x)
    (twistedBranchInclusion_stalk_isIso_of_eq_top M F.rightIdeal F.rightIdeal_cartier x)

end Frames

section Twists

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)

abbrev unionIdeal : (projectiveHypersurface q).IdealSheafData :=
  F.leftIdeal * F.rightIdeal

theorem unionIdeal_cartier : IsEffectiveCartierDivisor F.unionIdeal :=
  isEffectiveCartierDivisor_mul _ _ F.leftIdeal_cartier F.rightIdeal_cartier

/-- The ideal of the doubled union of the two families. -/
abbrev doubleUnionIdeal : (projectiveHypersurface q).IdealSheafData :=
  F.unionIdeal ^ 2

theorem doubleUnionIdeal_cartier : IsEffectiveCartierDivisor F.doubleUnionIdeal := by
  rw [doubleUnionIdeal, pow_two]
  exact isEffectiveCartierDivisor_mul _ _ F.unionIdeal_cartier F.unionIdeal_cartier

abbrev unionTwist : (projectiveHypersurface q).Modules :=
  invertibleSheaf F.unionIdeal

instance unionTwist_invertible :
    SheafOfModules.IsInvertible (projectiveHypersurface q).presheaf
      (projectiveHypersurface q).ringCatSheaf.property F.unionTwist :=
  haveI := F.unionIdeal_cartier
  isInvertible_invertibleSheaf F.unionIdeal

/-- The ambient twist for the branch sheaves, the dual of the squared union ideal. -/
abbrev doubleUnionTwist : (projectiveHypersurface q).Modules :=
  invertibleSheaf F.doubleUnionIdeal

instance doubleUnionTwist_invertible :
    SheafOfModules.IsInvertible (projectiveHypersurface q).presheaf
      (projectiveHypersurface q).ringCatSheaf.property F.doubleUnionTwist :=
  haveI := F.doubleUnionIdeal_cartier
  isInvertible_invertibleSheaf F.doubleUnionIdeal

end Twists

section Radical

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)

theorem sumIdeal_stalk_isRadical (x : projectiveHypersurface q) :
    (IdealSheafData.stalk (F.leftIdeal ⊔ F.rightIdeal) x).IsRadical := by
  rw [stalkIdeal_sup]
  by_cases hx : ∃ n, F.nodeStalkPoint n = x
  · obtain ⟨n, rfl⟩ := hx
    rw [show IdealSheafData.stalk F.leftIdeal (F.nodeStalkPoint n) ⊔
      IdealSheafData.stalk F.rightIdeal (F.nodeStalkPoint n) = _ from
      F.product_line_ideals_stalk_sup_eq_maximalIdeal n]
    exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.isRadical
  · have hOff : x ∉ Set.range (fun n : σ.NodeLabel =>
        (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k)) := by
      rintro ⟨n, hn⟩
      exact hx ⟨n, (F.nodeStalkPoint_eq_left n).trans hn⟩
    rcases F.product_line_ideals_stalk_eq_top_off_nodes x hOff with h | h
    · rw [show IdealSheafData.stalk F.leftIdeal x = ⊤ from h, top_sup_eq]
      exact fun _ _ => trivial
    · rw [show IdealSheafData.stalk F.rightIdeal x = ⊤ from h, sup_top_eq]
      exact fun _ _ => trivial

/-- Every affine section of the sum ideal has radical membership. -/
theorem sumIdeal_affine_isRadical (U : (projectiveHypersurface q).affineOpens) :
    ((F.leftIdeal ⊔ F.rightIdeal).ideal U).IsRadical := by
  let I := F.leftIdeal ⊔ F.rightIdeal
  let j := I.subschemeι
  intro t ht
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ht
  change t ∈ I.ideal U
  have hzero : j.app U.val (t ^ n) = 0 := by
    rw [← I.ker_subschemeι_app U] at hn
    exact hn
  rw [← I.ker_subschemeι_app U]
  change j.app U.val t = 0
  apply TopCat.Presheaf.section_ext I.subscheme.sheaf
  intro x hx
  change I.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) x hx (j.app U.val t) =
    I.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) x hx 0
  rw [map_zero, ← j.germ_stalkMap_apply U.val x hx t]
  change (I.subschemeι.stalkMap x).hom ((projectiveHypersurface q).presheaf.germ U.val
    (j x) hx t) = 0
  rw [← RingHom.mem_ker, ← stalkIdeal_ker_eq_ker_stalkMap I.subschemeι x,
    Scheme.IdealSheafData.ker_subschemeι]
  apply F.sumIdeal_stalk_isRadical (j x)
  refine Ideal.mem_radical_iff.mpr ⟨n, ?_⟩
  have hx' : j x ∈ U.val := hx
  change ((projectiveHypersurface q).presheaf.germ U.val (j x) hx').hom t ^ n ∈ _
  rw [← map_pow, IdealSheafData.stalk_eq_map_germ I _ U hx']
  exact Ideal.mem_map_of_mem _ hn

end Radical

section Transverse

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)

theorem stalk_dvd_cancel (x : projectiveHypersurface q)
    {a b : (projectiveHypersurface q).presheaf.stalk x}
    (ha : IdealSheafData.stalk F.leftIdeal x = Ideal.span {a})
    (hb : IdealSheafData.stalk F.rightIdeal x = Ideal.span {b})
    (s : (projectiveHypersurface q).presheaf.stalk x) (h : a ∣ b * s) : a ∣ s := by
  by_cases hx : ∃ n, F.nodeStalkPoint n = x
  · obtain ⟨n, rfl⟩ := hx
    let f := surfaceMap q
    have := F.surface.smooth
    have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
    have := (isRegular_of_smooth_over_field f).isRegularLocalRing_stalk (F.nodeStalkPoint n)
    have hd : ringKrullDim ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n)) = 2 :=
      (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f _ (F.node_isClosed n)).symm.trans
        (smooth_local_dimension 2 f _)
    have hsum : Ideal.span {a} ⊔ Ideal.span {b} = IsLocalRing.maximalIdeal _ := by
      rw [← ha, ← hb]
      exact F.product_line_ideals_stalk_sup_eq_maximalIdeal n
    exact isRegular_pair_dvd_cancel (isRegular_pair_of_maximalIdeal_eq hd hsum) s h
  · have hOff : x ∉ Set.range (fun n : σ.NodeLabel =>
        (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k)) := by
      rintro ⟨n, hn⟩
      exact hx ⟨n, (F.nodeStalkPoint_eq_left n).trans hn⟩
    rcases F.product_line_ideals_stalk_eq_top_off_nodes x hOff with hA | hB
    · have hunit := Ideal.span_singleton_eq_top.mp (ha.symm.trans hA)
      exact hunit.dvd
    · have hunit := Ideal.span_singleton_eq_top.mp (hb.symm.trans hB)
      obtain ⟨c, hc⟩ := h
      refine ⟨↑hunit.unit⁻¹ * c, ?_⟩
      calc
        s = ↑hunit.unit⁻¹ * (b * s) := by
          rw [← mul_assoc, show (↑hunit.unit⁻¹ : (projectiveHypersurface q).presheaf.stalk x) * b = 1
            from hunit.unit.inv_val, one_mul]
        _ = a * (↑hunit.unit⁻¹ * c) := by rw [hc]; ac_rfl

/-- In every affine chart, the second branch equation is a nonzerodivisor
modulo the first branch equation. -/
theorem affine_dvd_cancel (U : (projectiveHypersurface q).affineOpens)
    {a b : Γ(projectiveHypersurface q, U.val)}
    (ha : F.leftIdeal.ideal U = Ideal.span {a})
    (hb : F.rightIdeal.ideal U = Ideal.span {b})
    (s : Γ(projectiveHypersurface q, U.val)) (h : a ∣ b * s) : a ∣ s := by
  let j := F.leftIdeal.subschemeι
  rw [← Ideal.mem_span_singleton, ← ha, ← F.leftIdeal.ker_subschemeι_app U]
  change j.app U.val s = 0
  apply TopCat.Presheaf.section_ext F.leftIdeal.subscheme.sheaf
  intro y hy
  let x := j y
  have hx : x ∈ U.val := hy
  let e := ((projectiveHypersurface q).presheaf.germ U.val x hx).hom
  change F.leftIdeal.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) y hy (j.app U.val s) =
    F.leftIdeal.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) y hy 0
  rw [map_zero, ← j.germ_stalkMap_apply U.val y hx s]
  change (F.leftIdeal.subschemeι.stalkMap y).hom (e s) = 0
  have hL : IdealSheafData.stalk F.leftIdeal x = Ideal.span {e a} := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ U hx, ha, Ideal.map_span, Set.image_singleton]
  have hR : IdealSheafData.stalk F.rightIdeal x = Ideal.span {e b} := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ U hx, hb, Ideal.map_span, Set.image_singleton]
  have hs : e a ∣ e b * e s := by
    rw [← map_mul]
    exact map_dvd e h
  have hc := Ideal.mem_span_singleton.mpr (F.stalk_dvd_cancel x hL hR (e s) hs)
  have hj : RingHom.ker (F.leftIdeal.subschemeι.stalkMap y).hom = Ideal.span {e a} := by
    rw [← stalkIdeal_ker_eq_ker_stalkMap, Scheme.IdealSheafData.ker_subschemeι]
    exact hL
  exact RingHom.mem_ker.mp (hj.symm ▸ hc)

end Transverse

section BranchCharts

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)
    {T : Scheme} {J : Type} {g : projectiveHypersurface q ⟶ T}
    {V : J → T.Opens} {r m : ℕ} {H : Atlas g V r} (P : Stage H m)

theorem branchCharts (hm : 0 < m) (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, F.leftIdeal.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, F.rightIdeal.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i}) :
    BranchCharts (P.poleFrameOfProduct hm F.leftIdeal F.rightIdeal 2 affine hx hy)
      (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal)
      (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal) :=
  P.branchChartsOfProduct hm F.leftIdeal F.rightIdeal affine hx hy F.leftIdeal_cartier
    F.rightIdeal_cartier (fun i => F.sumIdeal_affine_isRadical ⟨_, affine i⟩)

end BranchCharts

section Induction

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)
    {T : Scheme} {J : Type} {g : projectiveHypersurface q ⟶ T}
    {V : J → T.Opens} {r : ℕ} {H : Atlas g V r}

local instance : Mono (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal) :=
  twistedBranchInclusion_mono F.doubleUnionTwist F.leftIdeal F.leftIdeal_cartier

local instance : Mono (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal) :=
  twistedBranchInclusion_mono F.doubleUnionTwist F.rightIdeal F.rightIdeal_cartier

/-- Recover the two marked divisor equations to the required precision.
The branch charts and local node data are those of the actual divisors
on the smooth surface. -/
theorem recover_equations
    (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, F.leftIdeal.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, F.rightIdeal.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i})
    (Q : ∀ n : σ.NodeLabel,
      (stalkFunctor (projectiveHypersurface q) (F.nodeStalkPoint n)).obj
        (dualizingModule (surfaceMap q)) ⟶
      ModuleCat.of ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n))
        ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n)))
    (interpolate : Function.Surjective (pushoutEvaluation
      F.nodeStalkPoint (F.cartierFramedNode F.doubleUnionTwist) Q))
    (hv : Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule F.unionTwist 1))
    (init : Nonempty (Stage H 1)) :
    Nonempty (Stage H (r+1)) := by
  let M := F.doubleUnionTwist
  have : Nonempty (projectiveHypersurface q) := F.surface.nonempty
  have : SmoothOfRelativeDimension 2 (surfaceMap q) := F.surface.smooth
  let : Fintype (σ.NodeLabel) := Fintype.ofFinite _
  have : Mono (twistedBranchInclusion M F.leftIdeal) :=
    twistedBranchInclusion_mono M F.leftIdeal F.leftIdeal_cartier
  have : Mono (twistedBranchInclusion M F.rightIdeal) :=
    twistedBranchInclusion_mono M F.rightIdeal F.rightIdeal_cartier
  have : M.IsQuasicoherent := cartierFrame_quasicoherent M
  have : (twistedBranchModule M F.leftIdeal).IsQuasicoherent :=
    twistedBranchModule_quasicoherent M F.leftIdeal F.leftIdeal_cartier
  have : (twistedBranchModule M F.rightIdeal).IsQuasicoherent :=
    twistedBranchModule_quasicoherent M F.rightIdeal F.rightIdeal_cartier
  obtain ⟨P⟩ := init
  exact Ratios.recover_equations (surfaceMap q) F.nodeStalkPoint (F.cartierFramedNode M)
    (F.cartierBranch_stalk_isIso_off_nodes M) Q interpolate
    (P.poleFrameUnion Nat.one_pos F.leftIdeal F.rightIdeal affine hx hy)
    (P.poleFrameOfProduct Nat.one_pos F.leftIdeal F.rightIdeal 2 affine hx hy)
    (F.branchCharts P Nat.one_pos affine hx hy) hv ⟨P⟩

end Induction

section BranchPullback

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)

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
  · have hOff : x ∉ Set.range (fun n : σ.NodeLabel =>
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

end BranchPullback

end LabelledSurface

#print axioms LabelledSurface.recover_equations
#print axioms LabelledSurface.unionIdeal_eq_inf

end HartshorneC.Full
