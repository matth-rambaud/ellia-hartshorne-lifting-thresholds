module

public import HartshorneC.FullConfiguration
public import HartshorneC.PrimePlaneArrangement
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public noncomputable section

namespace HartshorneC.Full

open PrimePlane

/-- Use every cubic-field label, including the two axes and the distinguished join. -/
abbrev cubicShape (p : ℕ) [Fact p.Prime] : Shape where
  Left := LeftLabel p (CubicField p)
  Right := RightLabel p (CubicField p)
  finiteLeft := Fintype.ofFinite _
  finiteRight := Fintype.ofFinite _
  edge := PrimePlane.edge

private theorem frameSpan_finrank_eq_two {K : Type} [Field K]
    (A : LineFrame K) (hA : A.independent) : Module.finrank K A.frameSpan = 2 := by
  have hinj : Function.Injective A.matrix.mulVecLin :=
    (A.independent_iff_mulVec_injective).mp hA
  have h := A.matrix.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at h
  change Module.finrank K A.matrix.mulVecLin.range = 2
  simpa only [Module.finrank_pi, Fintype.card_fin] using h

theorem not_le_of_distinct_frameSpan {K : Type} [Field K]
    {A B : LineFrame K} (hA : A.independent) (hB : B.independent)
    (hne : B.frameSpan ≠ A.frameSpan) : ¬ B.frameSpan ≤ A.frameSpan := by
  intro h
  exact hne (Submodule.eq_of_le_of_finrank_le h
    (by rw [frameSpan_finrank_eq_two B hB, frameSpan_finrank_eq_two A hA]))

private theorem left_map {p : ℕ} {K L : Type} [Field K] [Field L]
    (f : K →+* L) (i : LeftLabel p K) :
    (PrimePlane.leftLine i).map f = PrimePlane.leftLine (i.map (NormOne.map f)) :=
  PrimePlane.line_map f (.inl i)

private theorem right_map {p : ℕ} {K L : Type} [Field K] [Field L]
    (f : K →+* L) (j : RightLabel p K) :
    (PrimePlane.rightLine j).map f = PrimePlane.rightLine (j.map id (NormOne.map f)) :=
  PrimePlane.line_map f (.inr j)

/-- The complete configuration, with its geometry over every field extending the cubic field. -/
def cubicConfiguration (p : ℕ) [Fact p.Prime] : Configuration (cubicShape p) (CubicField p) where
  leftLine := PrimePlane.leftLine
  rightLine := PrimePlane.rightLine
  left_independent_map f i := PrimePlane.line_map_independent f (.inl i)
  right_independent_map f j := PrimePlane.line_map_independent f (.inr j)
  left_skew_map f := by
    intro i j hij
    rw [left_map, left_map]
    exact PrimePlane.left_skew (fun h => hij (Sum.inl.inj
      ((labelEmbedding f).injective (congrArg Sum.inl h))))
  right_skew_map f := by
    intro i j hij
    rw [right_map, right_map]
    exact PrimePlane.right_skew (fun h => hij (Sum.inr.inj
      ((labelEmbedding f).injective (congrArg Sum.inr h))))
  right_not_le_left_map f i j := by
    have hne : (Sum.inr j : Label p (CubicField p)) ≠ Sum.inl i := Sum.inr_ne_inl
    have hs := (PrimePlane.line_map_frameSpan_injective f).ne hne
    exact not_le_of_distinct_frameSpan
      (PrimePlane.line_map_independent f (.inl i)) (PrimePlane.line_map_independent f (.inr j)) hs
  crosses_iff_edge_map f i j := by
    rw [left_map, right_map, PrimePlane.crosses_iff_edge]
    rcases i with _|i <;> rcases j with b|j
    · rfl
    · rfl
    · rfl
    · change 1 + f j * f i + endpoint (j.map f) * endpoint (i.map f) = 0 ↔
          1 + (j : CubicField p) * (i : CubicField p) + endpoint j * endpoint i = 0
      rw [endpoint_map, endpoint_map, ← map_mul, ← map_mul, ← map_one f,
        ← map_add, ← map_add, map_eq_zero_iff f f.injective]

#print axioms cubicConfiguration

end HartshorneC.Full
