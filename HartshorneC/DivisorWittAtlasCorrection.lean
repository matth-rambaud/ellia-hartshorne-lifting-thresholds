module

public import HartshorneC.DivisorWittAtlasPair
public import HartshorneC.DivisorWittRowCorrectionAlgebra

/-! The corrected coordinate rows and their ratio discrepancies in a
common projective chart on an overlap. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules HartshorneC.Cech

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2] {X Y : Scheme.{u}}
  {i : X ⟶ Y} {j : X ⟶ wittProjectiveSpace k} {M : Y.Modules}
  [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure k)]

local notation "p" => j ≫ wittProjectiveStructure k
local notation "Ω" => Scheme.Hom.relativeDifferentials p
local notation "L" => coordinateLine j
local notation "𝒯" => normalSequence j (wittProjectiveStructure k)

variable {red : M ⟶ (Scheme.Modules.pushforward i).obj (coordinateLine j)} {U V : Y.Opens}
  (B : ParameterChartLift (k := k) (X := X) (Y := Y) (i := i) (j := j) (M := M) red U) (C : ParameterChartLift (k := k) (X := X) (Y := Y) (i := i) (j := j) (M := M) red V)
  (Q : B.Squares) (Q' : C.Squares)

variable {B}

def ParameterChartLift.Squares.correctedCoefficient
    (he : ExactReductionByTwo (i.app U).hom) (hs : Function.Surjective (i.app U).hom)
    (c : Fin 4 → Γ(X, i ⁻¹ᵁ U)) (l : Fin 4) : Γ(Y, U) :=
  Q.coefficient l - twiceLift he hs (c l)

theorem ParameterChartLift.Squares.reduce_correctedCoefficient
    (he : ExactReductionByTwo (i.app U).hom) (hs : Function.Surjective (i.app U).hom)
    (c : Fin 4 → Γ(X, i ⁻¹ᵁ U)) (l : Fin 4) :
    i.app U (Q.correctedCoefficient he hs c l) = B.coordinateRow l := by
  change (i.app U).hom (Q.coefficient l - twiceLift he hs (c l)) = _
  rw [map_sub, reduce_twiceLift, sub_zero, Q.reduce_coefficient]

theorem ParameterChartLift.Squares.unit_pivot_correctedCoefficient
    (he : ExactReductionByTwo (i.app U).hom) (hs : Function.Surjective (i.app U).hom)
    (c : Fin 4 → Γ(X, i ⁻¹ᵁ U)) [CharP Γ(X, i ⁻¹ᵁ U) 2] :
    IsUnit (Q.correctedCoefficient he hs c B.pivot) := by
  refine isUnit_of_exact_reduction_by_two he hs he.two_mul_two_eq_zero ?_
  rw [show (i.app U).hom (Q.correctedCoefficient he hs c B.pivot) = B.coordinateRow B.pivot
    from Q.reduce_correctedCoefficient he hs c B.pivot]
  exact B.isUnit_pivot_coordinate

variable (B)

theorem restrict_projectedDiscrepancy {F G : X.Modules} {V₀ W₀ : X.Opens} (h : W₀ ≤ V₀)
    (m : Fin 4 → (F ⟶ G)) (ℓ : Γ(F, V₀)) (c : Fin 4 → Γ(X, V₀)) :
    restrictSection h (projectedDiscrepancy m ℓ c) =
      projectedDiscrepancy m (restrictSection h ℓ) (restrictFunction h ∘ c) := by
  unfold projectedDiscrepancy
  change (res h).app G (∑ l, (m l).app V₀ (c l • ℓ)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact ((m l).app_presheaf_map (homOfLE h) (c l • ℓ)).symm.trans
    (congrArg ((m l).app W₀) (restrictSection_smul_eq h (c l) ℓ))

local notation "W" => U ⊓ V
local notation "W₀" => i ⁻¹ᵁ W
local notation "hL" => (inf_le_left : W ≤ U)
local notation "hR" => (inf_le_right : W ≤ V)
local notation "hL₀" => i.preimage_mono hL
local notation "hR₀" => i.preimage_mono hR
local notation "rL" => restrictFunction hL
local notation "rR" => restrictFunction hR
local notation "rL₀" => restrictFunction hL₀
local notation "rR₀" => restrictFunction hR₀
local notation "redW" => (i.app W).hom
local notation "eL" => restrictSection hL B.frame
local notation "eR" => restrictSection hR C.frame
local notation "eL₀" => fiberSection red W eL
local notation "eR₀" => fiberSection red W eR

variable (heL : ExactReductionByTwo (i.app U).hom) (hsL : Function.Surjective (i.app U).hom)
  (heR : ExactReductionByTwo (i.app V).hom) (hsR : Function.Surjective (i.app V).hom)
  (he : ExactReductionByTwo (i.app (U ⊓ V)).hom) (hs : Function.Surjective (i.app (U ⊓ V)).hom)
  (cL : Fin 4 → Γ(X, i ⁻¹ᵁ U)) (cR : Fin 4 → Γ(X, i ⁻¹ᵁ V))
  (lam : Γ(Y, U ⊓ V)) (hlam : restrictSection (inf_le_right : U ⊓ V ≤ V) C.frame =
    lam • restrictSection (inf_le_left : U ⊓ V ≤ U) B.frame)
  (d : Fin 4 → Γ(M, U ⊓ V))

local notation "x" => rL ∘ Q.correctedCoefficient heL hsL cL
local notation "y" => rR ∘ Q'.correctedCoefficient heR hsR cR

include hlam in
/-- After the two local corrections and the frame transition, the divided
difference has coefficient equal to the original divided difference
minus the left correction plus the right correction. -/
theorem corrected_coefficient_difference (v : Fin 4 → Γ(Y, W))
    (hv : ∀ l, v l • eL = d l)
    (hd : ∀ l, restrictSection hL (Q.section l) - restrictSection hR (Q'.section l) =
      (2 : ℕ) • d l) (l : Fin 4) :
    x l - lam * y l =
      twiceLift he hs (redW (v l) - rL₀ (cL l) + redW lam * rR₀ (cR l)) := by
  have hh := dividedCoefficient_identity B C lam hlam Q Q' l (v l)
    ((hd l).trans (congrArg ((2 : ℕ) • ·) (hv l).symm))
  have hd' : rL (Q.coefficient l) - lam * rR (Q'.coefficient l) = 2 * v l := by
    simpa only [ParameterChartLift.Squares.coefficient, map_add, map_mul, map_pow] using hh
  have hnL := twiceLift_natural heL hsL he hs rL rL₀ (affineReduction_restrict i hL) (cL l)
  have hnR := twiceLift_natural heR hsR he hs rR rR₀ (affineReduction_restrict i hR) (cR l)
  change rL (Q.coefficient l - twiceLift heL hsL (cL l)) -
    lam * rR (Q'.coefficient l - twiceLift heR hsR (cR l)) = _
  rw [map_sub, map_sub, hnL, hnR, map_add, map_sub, twiceLift_apply_reduce, twiceLift_mul, ← hd']
  ring

include hlam in
/-- The corrected section differences in a common frame are the image
of the source tangent field from the Čech correction. -/
theorem corrected_row_is_tangent (v : Fin 4 → Γ(Y, W)) (hv : ∀ l, v l • eL = d l)
    (sL : Γ((𝒯).X₂, i ⁻¹ᵁ U)) (sR : Γ((𝒯).X₂, i ⁻¹ᵁ V)) (τ : Γ((𝒯).X₁, W₀))
    (hSL : projectedDiscrepancy (coordinateTangentProjection j) (fiberSection red U B.frame) cL = sL)
    (hSR : projectedDiscrepancy (coordinateTangentProjection j) (fiberSection red V C.frame) cR = sR)
    (hτ : (𝒯).f.app W₀ τ =
      (∑ l : Fin 4, (coordinateTangentProjection j l).app W₀ (fiberSection red W (d l)) :
        Γ((𝒯).X₂, W₀)) -
        (restrictSection (M := (𝒯).X₂) hL₀ sL - restrictSection (M := (𝒯).X₂) hR₀ sR)) :
    projectedDiscrepancy (coordinateTangentProjection j) eL₀
      (fun l => redW (v l) - rL₀ (cL l) + redW lam * rR₀ (cR l)) = (𝒯).f.app W₀ τ := by
  rw [hτ, ← hSL, ← hSR, restrict_projectedDiscrepancy, restrict_projectedDiscrepancy,
    ← fiberSection_restrict red hL B.frame, ← fiberSection_restrict red hR C.frame,
    overlap_frame_transition_fibre B C lam hlam]
  simp only [projectedDiscrepancy, Function.comp_apply, add_smul, sub_smul, map_add, map_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum : (∑ l : Fin 4, (coordinateTangentProjection j l).app W₀ (redW (v l) • eL₀)
      : Γ((𝒯).X₂, W₀)) =
      ∑ l : Fin 4, (coordinateTangentProjection j l).app W₀ (fiberSection red W (d l)) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [← hv l, fiberSection_smul]
  have hterm : (∑ l : Fin 4, (coordinateTangentProjection j l).app W₀
      ((redW lam * rR₀ (cR l)) • eL₀) : Γ((𝒯).X₂, W₀)) =
      ∑ l : Fin 4, (coordinateTangentProjection j l).app W₀ (rR₀ (cR l) • redW lam • eL₀) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_comm (redW lam), mul_smul]
  rw [hsum, hterm]
  abel

include hlam in
/-- Comparison of the normalized ratios of the two corrected local maps
on the common chart, using the tangent field on the special fibre. -/
theorem corrected_overlap_ratio_difference (v : Fin 4 → Γ(Y, W)) (hv : ∀ l, v l • eL = d l)
    (hd : ∀ l, restrictSection hL (Q.section l) - restrictSection hR (Q'.section l) =
      (2 : ℕ) • d l)
    (sL : Γ((𝒯).X₂, i ⁻¹ᵁ U)) (sR : Γ((𝒯).X₂, i ⁻¹ᵁ V)) (τ : Γ((𝒯).X₁, W₀))
    (hSL : projectedDiscrepancy (coordinateTangentProjection j) (fiberSection red U B.frame) cL = sL)
    (hSR : projectedDiscrepancy (coordinateTangentProjection j) (fiberSection red V C.frame) cR = sR)
    (hτ : (𝒯).f.app W₀ τ =
      (∑ l : Fin 4, (coordinateTangentProjection j l).app W₀ (fiberSection red W (d l)) :
        Γ((𝒯).X₂, W₀)) -
        (restrictSection (M := (𝒯).X₂) hL₀ sL - restrictSection (M := (𝒯).X₂) hR₀ sR))
    (hu : IsUnit (x B.pivot)) (hw : W₀ ≤ j ⁻¹ᵁ wittCoordinateOpen k B.pivot)
    (r s : Fin 4 → Γ(Y, W)) (hr : ∀ l, r l * x B.pivot = x l)
    (ht : ∀ l, s l * y B.pivot = y l)
    (hS : ∀ l, redW (s l) = pullbackRatio j B.pivot hw l) (l : Fin 4) :
    r l - s l = twiceLift he hs (evalAt Ω τ
      ((Scheme.Hom.universalRelativeDerivation p).d (pullbackRatio j B.pivot hw l))) := by
  let δ (m : Fin 4) := redW (v m) - rL₀ (cL m) + redW lam * rR₀ (cR m)
  let a := evalAt (inverseCoordinateLine j) eL₀ (pullbackInvCoordinate j B.pivot hw)
  have ha := (coordinateRow_of_frame j B.pivot hw eL₀ (rL₀ ∘ B.coordinateRow)
    (chartRestriction_coordinate_spec B hL)).1
  have hred (m : Fin 4) : redW (x m) = (rL₀ ∘ B.coordinateRow) m :=
    (affineReduction_restrict i hL _).trans (congrArg rL₀ (Q.reduce_correctedCoefficient heL hsL cL m))
  have hmul : redW (x B.pivot) * a = 1 := (congrArg (· * a) (hred B.pivot)).trans ha
  have hh (m : Fin 4) : x m - lam * y m = twiceLift he hs (δ m) :=
    corrected_coefficient_difference B C Q Q' heL hsL heR hsR he hs cL cR lam hlam d v hv hd m
  have ht' : s l * (lam * y B.pivot) = lam * y l := by rw [mul_left_comm, ht]
  refine (normalized_ratio_difference he hs _ _ _ _ _ _ a _ _ hu hmul
    (hr l) ht' (hh l) (hh B.pivot)).trans ?_
  apply congrArg (twiceLift he hs)
  rw [hS]
  change (δ l - _ * δ B.pivot) * a = _
  rw [← evalAt_projectedTangentDiscrepancy j B.pivot hw eL₀ δ l,
    corrected_row_is_tangent B C cL cR lam hlam d v hv sL sR τ hSL hSR hτ,
    evalAt_tangent_inclusion j B.pivot hw l τ]

#print axioms corrected_overlap_ratio_difference

end HartshorneC.WittCurve
