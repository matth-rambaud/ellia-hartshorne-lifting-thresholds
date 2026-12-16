module

public import HartshorneC.DivisorWittCharts
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningMorphism.Affine

/-! Affine neighbourhoods of the embedded special fibre and their opens in an abstract lift. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Stacks.Thickenings

namespace HartshorneC.WittCurve

universe u

variable {T C Y : Scheme.{u}} (e : C ⟶ T) {i : C ⟶ Y} (hi : IsThickening i)

/-- The open of the abstract lift corresponding to the preimage of an ambient open. -/
def liftedSourceOpen (U : T.Opens) : Y.Opens :=
  hi.opensCongr (e ⁻¹ᵁ U)

@[simp] theorem preimage_liftedSourceOpen (U : T.Opens) :
    i ⁻¹ᵁ liftedSourceOpen e hi U = e ⁻¹ᵁ U :=
  hi.preimage_opensCongr _

theorem liftedSourceOpen_mono : Monotone (liftedSourceOpen e hi) :=
  fun _ _ h => hi.opensCongr.monotone (e.preimage_mono h)

@[simp] theorem liftedSourceOpen_inf (U V : T.Opens) :
    liftedSourceOpen e hi (U ⊓ V) = liftedSourceOpen e hi U ⊓ liftedSourceOpen e hi V := by
  rw [liftedSourceOpen, e.preimage_inf, OrderIso.map_inf]
  rfl

theorem liftedSourceOpen_isAffine [IsAffineHom e] {U : T.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (liftedSourceOpen e hi U) := by
  apply (isAffineOpen_iff_isAffineOpen_preimage hi _).mpr
  rw [preimage_liftedSourceOpen]
  exact hU.preimage e

theorem iSup_liftedSourceOpen_eq_top_of_preimage_cover {J : Type*} (U : J → T.Opens)
    (hU : (⨆ a, e ⁻¹ᵁ U a) = ⊤) :
    (⨆ a, liftedSourceOpen e hi (U a)) = ⊤ := by
  change (⨆ a, hi.opensCongr (e ⁻¹ᵁ U a)) = ⊤
  rw [← OrderIso.map_iSup, hU, OrderIso.map_top]

theorem iSup_preimage_eq_top_of_sum_cover {J K : Type*} (U : J → T.Opens) (V : K → T.Opens)
    (hV : ∀ b, e ⁻¹ᵁ V b = ⊥) (hcov : (⨆ a, Sum.elim U V a) = ⊤) :
    (⨆ a, e ⁻¹ᵁ U a) = ⊤ := by
  have hc := e.iSup_preimage_eq_top hcov
  refine top_unique (hc ▸ iSup_le fun a => ?_)
  cases a with
  | inl a => exact le_iSup (fun b => e ⁻¹ᵁ U b) a
  | inr b => simpa only [Sum.elim_inr, hV] using bot_le

/-- A finite affine cover with a chosen local property at each chart meeting the
special fibre, and affine charts disjoint from the fibre on the complement. -/
theorem exists_finite_embedded_affine_cover [IsClosedImmersion e] [CompactSpace T]
    (P : T.affineOpens → Prop)
    (hgood : ∀ x : C, ∃ U : T.affineOpens, e x ∈ U.val ∧ P U) :
    ∃ (J K : Type u) (_ : Finite J) (_ : Finite K)
      (U : J → T.affineOpens) (V : K → T.affineOpens),
      (∀ a, P (U a)) ∧ (∀ b, e ⁻¹ᵁ (V b).val = ⊥) ∧
        (⨆ a, (Sum.elim U V a).val) = ⊤ := by
  classical
  have hl (x : T) : ∃ U : T.affineOpens, x ∈ U.val ∧ (P U ∨ e ⁻¹ᵁ U.val = ⊥) := by
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨U, hU, h⟩ := hgood y
      exact ⟨U, hU, Or.inl h⟩
    · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hsub⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (Set.range e)ᶜ from hx) e.isClosedEmbedding.isClosed_range.isOpen_compl
      refine ⟨⟨U, hU⟩, hxU, Or.inr (bot_unique fun y hy => ?_)⟩
      exact (hsub hy ⟨y, rfl⟩).elim
  choose A hxA hA using hl
  obtain ⟨F, hF⟩ := (isCompact_univ (X := T)).elim_finite_subcover
    (fun x => ((A x).val : Set T)) (fun x => (A x).val.isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxA x⟩)
  let J := {x : F // P (A x.val)}
  let K := {x : F // ¬ P (A x.val)}
  let U (a : J) := A a.val.val
  let V (b : K) := A b.val.val
  refine ⟨J, K, inferInstance, inferInstance, U, V, fun a => a.property,
    fun b => (hA b.val.val).resolve_left b.property, top_unique fun x _ => ?_⟩
  obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  by_cases hy : P (A y)
  · exact Opens.mem_iSup.mpr ⟨Sum.inl ⟨⟨y, hyF⟩, hy⟩, hxy⟩
  · exact Opens.mem_iSup.mpr ⟨Sum.inr ⟨⟨y, hyF⟩, hy⟩, hxy⟩

variable [IsClosedImmersion e]

/-- An open in the abstract lift can be enforced by shrinking an ambient neighbourhood
of a point of the special fibre. -/
theorem exists_affineOpen_liftedSourceOpen_le {W : T.Opens} {O : Y.Opens} {x : C}
    (hx : e x ∈ W) (hO : i x ∈ O) :
    ∃ U : T.affineOpens, e x ∈ U.val ∧ U.val ≤ W ∧ liftedSourceOpen e hi U.val ≤ O := by
  let Z : Set T := e '' (↑(i ⁻¹ᵁ O) : Set C)ᶜ
  have hZ : IsClosed Z := e.isClosedEmbedding.isClosedMap _ (i ⁻¹ᵁ O).isOpen.isClosed_compl
  have hxZ : e x ∉ Z := by
    rintro ⟨y, hy, he⟩
    exact hy (e.isClosedEmbedding.injective he ▸ hO)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hsub⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show e x ∈ (W : Set T) ∩ Zᶜ from ⟨hx, hxZ⟩) (W.isOpen.inter hZ.isOpen_compl)
  refine ⟨⟨U, hU⟩, hxU, fun _ hy => (hsub hy).1, ?_⟩
  rw [← hi.opensCongr_preimage O]
  apply hi.opensCongr.monotone
  intro y hy
  by_contra hn
  exact (hsub hy).2 ⟨y, hn, rfl⟩

/-- On an ambient affine chart inside a prescribed open, the special-fibre preimage
admits an étale parameter and the lifted source chart lies in a prescribed open. -/
theorem exists_ambient_affine_etale_parameter_in_lifted_open
    {k : Type u} [Field k] (p₀ : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p₀]
    {W : T.Opens} {O : Y.Opens} {x : C} (hx : e x ∈ W) (hO : i x ∈ O) :
    ∃ U : T.affineOpens, e x ∈ U.val ∧ U.val ≤ W ∧ liftedSourceOpen e hi U.val ≤ O ∧
      let : Algebra k Γ(C, e ⁻¹ᵁ U.val) := parameterChartAlgebra p₀ _
      ∃ g : Polynomial k →ₐ[k] Γ(C, e ⁻¹ᵁ U.val), g.Etale := by
  obtain ⟨V, hV, hVW, hVO⟩ := exists_affineOpen_liftedSourceOpen_le e hi hx hO
  obtain ⟨s, hs, hg⟩ := exists_ambient_basic_etale_parameter p₀ e V.property hV
  have hle := T.basicOpen_le s
  exact ⟨⟨T.basicOpen s, V.property.basicOpen s⟩, hs, hle.trans hVW,
    (liftedSourceOpen_mono e hi hle).trans hVO, hg⟩

#print axioms exists_finite_embedded_affine_cover
#print axioms exists_ambient_affine_etale_parameter_in_lifted_open

end HartshorneC.WittCurve
