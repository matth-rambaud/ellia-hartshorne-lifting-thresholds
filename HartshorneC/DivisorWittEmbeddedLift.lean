module

public import HartshorneC.DivisorWittEmpty
public import HartshorneC.DivisorWittAtlasCech
public import HartshorneC.DivisorWittAtlasCorrection
public import HartshorneC.IncidenceWittLineFrameAtlas
public import HartshorneC.WittCoverOverlap
public import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

/-! Every smooth projective space curve over a perfect field of
characteristic two has a flat embedded first Witt lift. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules HartshorneC.Cech

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2] {X : Scheme.{u}}
  (j : X ⟶ wittProjectiveSpace k) [IsClosedImmersion j]
  [SmoothOfRelativeDimension 1 (j ≫ wittProjectiveStructure k)]

local notation "p" => j ≫ wittProjectiveStructure k
local notation "T" => wittProjectiveSpace (FirstWitt k)
local notation "pT" => wittProjectiveStructure (FirstWitt k)
local notation "ρ" => wittProjectiveMap (wittTwoReduction k)
local notation "e" => j ≫ ρ

/-- The nonempty case of the embedded first Witt lifting theorem. -/
theorem exists_flat_embedded_firstWitt_nonempty [Nonempty X] :
    ∃ (Y : Scheme.{u}) (m : Y ⟶ T) (s : X ⟶ Y),
      IsClosedImmersion m ∧ Flat (m ≫ pT) ∧ IsPullback j s ρ m := by
  let : IsProper (wittProjectiveStructure k) :=
    Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  let : IsProper p := inferInstance
  let : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨Y, g, i, hg, hp, M, hM, ⟨eL⟩⟩ := exists_witt_lift_and_coordinate_line j
  let : Flat g := hg
  let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
  let : IsClosedImmersion i := hi.1
  obtain ⟨J, K, hJ, hK, A, A', B, hpivot, hdisjoint, hcover⟩ :=
    exists_finite_ambient_parameterChartLift_cover (j := j) hi eL hM
  let : Finite J := hJ
  let : Finite K := hK
  let U (a : J) := liftedSourceOpen e hi (A a).val
  let V (a : J) := i ⁻¹ᵁ U a
  have hU (a : J) : IsAffineOpen (U a) := (B a).isAffineOpen
  have hpairs (a b : J) : IsAffineOpen (U a ⊓ U b) := by
    change IsAffineOpen (liftedSourceOpen e hi (A a).val ⊓ liftedSourceOpen e hi (A b).val)
    rw [← liftedSourceOpen_inf]
    exact liftedSourceOpen_isAffine e hi ((A a).property.inf (A b).property)
  have hpairs₀ (a b : J) : IsAffineOpen (i ⁻¹ᵁ (U a ⊓ U b)) := (hpairs a b).preimage i
  have htriples (a b c : J) : IsAffineOpen (U a ⊓ U b ⊓ U c) := by
    change IsAffineOpen (liftedSourceOpen e hi (A a).val ⊓ liftedSourceOpen e hi (A b).val ⊓
      liftedSourceOpen e hi (A c).val)
    rw [← liftedSourceOpen_inf, ← liftedSourceOpen_inf]
    exact liftedSourceOpen_isAffine e hi (((A a).property.inf (A b).property).inf (A c).property)
  have hV : ⊤ ≤ iSup V := by
    have hc : (⨆ a : J ⊕ K, Sum.elim (fun a => (A a).val) (fun b => (A' b).val) a) = ⊤ := by
      rw [← hcover]
      congr 1
      funext a
      cases a <;> rfl
    have h := iSup_preimage_eq_top_of_sum_cover e (fun a => (A a).val) (fun b => (A' b).val)
      hdisjoint hc
    simpa only [V, U, preimage_liftedSourceOpen] using h.ge
  have he (a : J) := exact_reduction_on_affine_witt_fibre hp (U a) (hU a)
  let Q : ∀ a, (B a).Squares := fun a => Classical.choice ((B a).nonempty_squares (he a).2)
  obtain ⟨d, s, τ, hd, hτ⟩ := exists_atlas_tangent_correction B Q hp hV hpairs hpairs₀ htriples
  have hsc (a : J) := exists_homogeneous_coordinate_correction j (B a).pivot (B a).lies_in_chart
    (fiberSection (lineFrameReduction eL) (U a) (B a).frame) (B a).coordinateRow
    (B a).coordinateRow_spec (s a)
  choose c hc hcs using hsc
  let c' (a : J) := (Q a).correctedCoefficient (he a).1 (he a).2 (c a)
  have hu (a : J) : IsUnit (c' a (B a).pivot) := by
    let : CharP Γ(X, V a) 2 := charTwo_of_nonempty_open p (V a) (B a).fibre_ne_bot
    exact (Q a).unit_pivot_correctedCoefficient (he a).1 (he a).2 (c a)
  let f (a : J) := projectiveMapOfChartRow g (c' a) (hu a)
  have hbase (a : J) : f a ≫ pT = (U a).ι ≫ g :=
    projectiveMapOfChartRow_comp_structure g (c' a) (hu a)
  have hred (a : J) : liftedChartReduction e hi (A a).val ≫ f a = (e ⁻¹ᵁ (A a).val).ι ≫ e := by
    refine projectiveMapOfChartRow_reduces_of_ratio j hp (hpivot a) (c' a) (hu a)
      ?_
    dsimp only
    intro l
    change (i.app (U a)).hom (c' a l) = (i.app (U a)).hom (c' a (B a).pivot) *
      pullbackRatio j (B a).pivot (B a).lies_in_chart l
    have h (m : Fin 4) : (i.app (U a)).hom (c' a m) = (B a).coordinateRow m :=
      (Q a).reduce_correctedCoefficient (he a).1 (he a).2 (c a) m
    rw [h, h]
    exact (coordinateRow_of_frame j (B a).pivot (B a).lies_in_chart
      (fiberSection (lineFrameReduction eL) (U a) (B a).frame)
      (B a).coordinateRow (B a).coordinateRow_spec).2 l
  refine exists_flat_witt_closed_image_of_lifted_charts j hp A A' hcover hdisjoint f hbase hred ?_
  intro a b
  -- Apply the paired ratio formula to the restrictions of the two corrected maps.
  let W := U a ⊓ U b
  let W₀ := i ⁻¹ᵁ W
  let R (l : Fin 4) := d l a b
  have hd' (l : Fin 4) : restrictSection (inf_le_left : W ≤ U a) ((Q a).section l) -
      restrictSection (inf_le_right : W ≤ U b) ((Q b).section l) = (2 : ℕ) • R l := hd l a b
  let hredW := exact_reduction_on_affine_witt_fibre hp W (hpairs a b)
  obtain ⟨lam, hunit, hlam⟩ := exists_overlap_frame_transition (B a) (B b)
  choose v hv using fun l => ((B a).frame_bijective W inf_le_left).surjective (R l)
  have hw : W₀ ≤ j ⁻¹ᵁ wittCoordinateOpen k (B a).pivot :=
    (i.preimage_mono (inf_le_left : W ≤ U a)).trans (B a).lies_in_chart
  let Wamb : (T).affineOpens := ⟨(A a).val ⊓ (A b).val, (A a).property.inf (A b).property⟩
  have hA : W = liftedSourceOpen e hi Wamb.val := (liftedSourceOpen_inf e hi _ _).symm
  have hWD : Wamb.val ≤ wittCoordinateOpen (FirstWitt k) (B a).pivot :=
    inf_le_left.trans (hpivot a)
  refine ideal_maps_eq_of_witt_overlap_ratio_difference j hp hA (W := Wamb) inf_le_left
    inf_le_right (inf_le_left : W ≤ U a) (inf_le_right : W ≤ U b) hWD (f a) (f b)
    (hred a) (hred b) (hbase a) (hbase b) (τ a b) hredW.1 hredW.2 ?_
  dsimp only
  intro l
  let hfD := nativeRestrictedLiftedChartMap_preimage_of_le e hi hA (hred a)
    (inf_le_left : W ≤ U a) (inf_le_left : Wamb.val ≤ (A a).val) hWD
  let hgD := nativeRestrictedLiftedChartMap_preimage_of_le e hi hA (hred b)
    (inf_le_right : W ≤ U b) (inf_le_right : Wamb.val ≤ (A b).val) hWD
  let D := wittCoordinateOpen (FirstWitt k) (B a).pivot
  let r (m : Fin 4) := chartMapOnSections (Y.homOfLE (inf_le_left : W ≤ U a) ≫ f a)
    D hfD (Stacks.AlgebraicGeometry.ProjEulerSequence.chartFracSection _ 3 (B a).pivot m)
  let t (m : Fin 4) := chartMapOnSections (Y.homOfLE (inf_le_right : W ≤ U b) ≫ f b)
    D hgD (Stacks.AlgebraicGeometry.ProjEulerSequence.chartFracSection _ 3 (B a).pivot m)
  change r l - t l = twiceLift hredW.1 hredW.2 (evalAt _ (τ a b)
    ((Scheme.Hom.universalRelativeDerivation p).d (pullbackRatio j (B a).pivot hw l)))
  have huW : IsUnit (restrictFunction (inf_le_left : W ≤ U a) (c' a (B a).pivot)) :=
    (hu a).map (restrictFunction (inf_le_left : W ≤ U a))
  apply corrected_overlap_ratio_difference (B a) (B b) (Q a) (Q b)
    (he a).1 (he a).2 (he b).1 (he b).2 hredW.1 hredW.2 (c a) (c b) lam hlam R v hv hd'
    (s a) (s b) (τ a b) (hcs a) (hcs b) (hτ a b) huW hw r t
  · intro l'
    exact projectiveMapOfChartRow_restrict_ratio_mul g (c' a) (hu a) inf_le_left (B a).pivot l' hfD
  · intro l'
    exact projectiveMapOfChartRow_restrict_ratio_mul g (c' b) (hu b) inf_le_right (B a).pivot l' hgD
  · intro l'
    exact nativeRestrictedLiftedChartMap_reduce_ratio j hp hA
      (inf_le_right : W ≤ U b) (inf_le_right : Wamb.val ≤ (A b).val) hWD (f b) (hred b) l'

/-- The special fibre of the closed embedded lift is the given smooth
curve, with its given embedding. -/
theorem exists_flat_embedded_firstWitt :
    ∃ (Y : Scheme.{u}) (m : Y ⟶ T) (s : X ⟶ Y),
      IsClosedImmersion m ∧ Flat (m ≫ pT) ∧ IsPullback j s ρ m := by
  by_cases h : Nonempty X
  · let : Nonempty X := h
    exact exists_flat_embedded_firstWitt_nonempty j
  · let : IsEmpty X := not_nonempty_iff.mp h
    exact exists_flat_closed_image_of_empty pT ρ j

#print axioms exists_flat_embedded_firstWitt

end HartshorneC.WittCurve
