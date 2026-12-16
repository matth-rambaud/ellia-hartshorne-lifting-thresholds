module

public import HartshorneC.IncidenceCartier

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors

namespace HartshorneC

theorem exists_stalk_generator_of_cartier {X : Scheme} (I : X.IdealSheafData)
    (hI : IsEffectiveCartierDivisor I) (x : X) :
    ∃ a : X.presheaf.stalk x, IdealSheafData.stalk I x = Ideal.span {a} := by
  obtain ⟨U, hU, hx, a, -, ha⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I hI x
  refine ⟨(X.presheaf.germ U x hx).hom a, ?_⟩
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hx, ha, Ideal.map_span, Set.image_singleton]

/-- In a two-dimensional regular local ring, two elements generating the
maximal ideal form a regular sequence. -/
theorem isRegular_pair_of_maximalIdeal_eq {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 2) {a b : R}
    (h : Ideal.span {a} ⊔ Ideal.span {b} = IsLocalRing.maximalIdeal R) :
    RingTheory.Sequence.IsRegular R [a, b] := by
  have hl : Ideal.ofList [a, b] = IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList, show {u | u ∈ [a, b]} = ({a, b} : Set R) by ext; simp,
      ← Set.singleton_union, Ideal.span_union, h]
  have hlen : ([a, b] : List R).length = (IsLocalRing.maximalIdeal R).spanFinrank := by
    have hn := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hd] at hn
    exact_mod_cast hn.symm
  exact ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    R).1 [a, b] hl hlen).1

namespace LabelledSurface

open Configuration

variable {p d : ℕ} {k : Type} [Field k] {ι : ZMod p →+* k} {D : Configuration ι}
  {q : grading k d} (F : LabelledSurface D q)

theorem node_isClosed (n : NodeLabel ι) :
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
theorem node_regular_parameters [NeZero p] (n : NodeLabel ι) :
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

end LabelledSurface
end HartshorneC
