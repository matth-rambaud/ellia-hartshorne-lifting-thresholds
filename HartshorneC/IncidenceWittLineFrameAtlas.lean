module

public import HartshorneC.DivisorWittAtlasChart
public import HartshorneC.IncidenceWittLineFrameChart

/-! Realization of each local parameter chart of the lifted atlas. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Stacks.Thickenings

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {C Y : Scheme.{u}} {i : C ⟶ Y} {j : C ⟶ wittProjectiveSpace k} {M : Y.Modules}

local notation "T" => wittProjectiveSpace (FirstWitt k)
local notation "ρ" => wittProjectiveMap (wittTwoReduction k)
local notation "e" => j ≫ ρ

/-- Each point of the special fibre has an ambient affine chart carrying
all the data of a parameter chart for the lifted line bundle. -/
theorem exists_ambient_parameterChartLift
    [IsClosedImmersion j] [SmoothOfRelativeDimension 1 (j ≫ wittProjectiveStructure k)]
    (hi : IsThickening i) (eL : (Scheme.Modules.pullback i).obj M ≅ coordinateLine j)
    (hM : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property M)
    (x : C) :
    ∃ (A : (T).affineOpens), e x ∈ A.val ∧
      ∃ B : ParameterChartLift (j := j) (lineFrameReduction eL) (liftedSourceOpen e hi A.val),
        A.val ≤ wittCoordinateOpen (FirstWitt k) B.pivot := by
  let : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp hM
  obtain ⟨O, hxO, s, hs⟩ := exists_line_frame_and_fiber_frame eL (i x)
  obtain ⟨A, pivot, second, hxA, hApivot, hAO, hne, hVle, g, E, hg, hDz, hsq, hu⟩ :=
    exists_ambient_parameter_chart_with_unit_ratio hi (j := j) hxO
  let U := liftedSourceOpen e hi A.val
  have hxV : x ∈ i ⁻¹ᵁ U := by
    change x ∈ i ⁻¹ᵁ liftedSourceOpen e hi A.val
    rwa [preimage_liftedSourceOpen]
  have hU₀ : IsAffineOpen (i ⁻¹ᵁ U) := by
    change IsAffineOpen (i ⁻¹ᵁ liftedSourceOpen e hi A.val)
    rw [preimage_liftedSourceOpen]
    exact A.property.preimage e
  have hne₀ : i ⁻¹ᵁ U ≠ ⊥ := fun h => (h ▸ hxV : x ∈ (⊥ : C.Opens)).elim
  have hf (W : Y.Opens) (h : W ≤ U) :
      restrictSection h (restrictSection hAO s) = restrictSection (h.trans hAO) s := by
    change (M.presheaf.map _ ≫ M.presheaf.map _) s = M.presheaf.map _ s
    rw [← Functor.map_comp]
    rfl
  refine ⟨A, hxA, ⟨
    { isAffineOpen := liftedSourceOpen_isAffine e hi A.property
      isAffineOpen_fibre := hU₀
      fibre_ne_bot := hne₀
      pivot := pivot
      second := second
      pivots_ne := hne
      lies_in_chart := hVle
      frame := restrictSection hAO s
      frame_bijective := fun W h => ?_
      reduced_frame_bijective := fun W h => ?_
      parameter := g
      parameter_etale := hg
      differential := E
      parameter_normalized := hDz
      squares := hsq
      second_unit := hu }, hApivot⟩⟩
  · rw [hf W h]
    exact (hs W (h.trans hAO)).1
  · rw [hf W h]
    exact (hs W (h.trans hAO)).2

/-- The projective ambient has a finite affine cover with parameter charts
along the special fibre and affine opens disjoint from it. -/
theorem exists_finite_ambient_parameterChartLift_cover
    [IsClosedImmersion j] [SmoothOfRelativeDimension 1 (j ≫ wittProjectiveStructure k)]
    (hi : IsThickening i) (eL : (Scheme.Modules.pullback i).obj M ≅ coordinateLine j)
    (hM : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property M) :
    ∃ (J K : Type u) (_ : Finite J) (_ : Finite K)
      (A : J → (T).affineOpens) (A' : K → (T).affineOpens)
      (B : ∀ a, ParameterChartLift (j := j) (lineFrameReduction eL) (liftedSourceOpen e hi (A a).val)),
      (∀ a, (A a).val ≤ wittCoordinateOpen (FirstWitt k) (B a).pivot) ∧
        (∀ b, e ⁻¹ᵁ (A' b).val = ⊥) ∧ (⨆ a, (Sum.elim A A' a).val) = ⊤ := by
  let P (A : (T).affineOpens) : Prop :=
    ∃ B : ParameterChartLift (j := j) (lineFrameReduction eL) (liftedSourceOpen e hi A.val),
      A.val ≤ wittCoordinateOpen (FirstWitt k) B.pivot
  obtain ⟨J, K, hJ, hK, A, A', hA, hA', hcov⟩ :=
    exists_finite_embedded_affine_cover e P (exists_ambient_parameterChartLift hi eL hM)
  choose B hB using hA
  exact ⟨J, K, hJ, hK, A, A', B, hB, hA', hcov⟩

#print axioms exists_ambient_parameterChartLift
#print axioms exists_finite_ambient_parameterChartLift_cover

end HartshorneC.WittCurve
