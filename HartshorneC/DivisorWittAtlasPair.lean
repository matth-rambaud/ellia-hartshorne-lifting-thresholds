module

public import HartshorneC.DivisorWittAtlasRestriction
public import HartshorneC.DivisorWittOverlapConstruction

/-! Changes of line frame and differential frame for the actual sections
and their divided differences on an affine overlap. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules HartshorneC.Cech

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2] {X Y : Scheme.{u}}
  {i : X ⟶ Y} {j : X ⟶ wittProjectiveSpace k} {M : Y.Modules}
  [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure k)]

local notation "p" => j ≫ wittProjectiveStructure k
local notation "Ω" => Scheme.Hom.relativeDifferentials p
local notation "L" => coordinateLine j
local notation "N" => (normalSequence j (wittProjectiveStructure k)).X₃

variable {red : M ⟶ (Scheme.Modules.pushforward i).obj (coordinateLine j)} {U V : Y.Opens}
  (B : ParameterChartLift (k := k) (X := X) (Y := Y) (i := i) (j := j) (M := M) red U) (C : ParameterChartLift (k := k) (X := X) (Y := Y) (i := i) (j := j) (M := M) red V)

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

theorem exists_overlap_frame_transition :
    ∃ lam : Γ(Y, W), IsUnit lam ∧ eR = lam • eL := by
  obtain ⟨lam, hlam⟩ := (B.frame_bijective W hL).surjective eR
  obtain ⟨μ, hμ⟩ := (C.frame_bijective W hR).surjective eL
  change lam • eL = eR at hlam
  change μ • eR = eL at hμ
  have he : μ * lam = 1 := (B.frame_bijective W hL).injective (by rw [mul_smul, hlam, hμ, one_smul])
  exact ⟨lam, isUnit_iff_exists_inv.mpr ⟨μ, (mul_comm _ _).trans he⟩, hlam.symm⟩

variable (lam : Γ(Y, U ⊓ V)) (hlam :
  restrictSection (inf_le_right : U ⊓ V ≤ V) C.frame =
    lam • restrictSection (inf_le_left : U ⊓ V ≤ U) B.frame)

include hlam in
theorem overlap_frame_transition_fibre : eR₀ = redW lam • eL₀ := by
  exact (congrArg (fiberSection red W) hlam).trans (fiberSection_smul red W lam eL)

include hlam in
theorem overlap_coordinateRow_transition (l : Fin 4) :
    rL₀ (B.coordinateRow l) = redW lam * rR₀ (C.coordinateRow l) := by
  apply (B.reduced_frame_bijective W hL).injective
  change rL₀ (B.coordinateRow l) • eL₀ = (redW lam * rR₀ (C.coordinateRow l)) • eL₀
  rw [← chartRestriction_coordinate_spec B hL l, mul_comm, mul_smul,
    ← overlap_frame_transition_fibre B C lam hlam, ← chartRestriction_coordinate_spec C hR l]

variable
  (E E' : Γ(Scheme.Hom.relativeDifferentials (j ≫ wittProjectiveStructure k), i ⁻¹ᵁ (U ⊓ V))
    ≃ₗ[Γ(X, i ⁻¹ᵁ (U ⊓ V))] Γ(X, i ⁻¹ᵁ (U ⊓ V)))
  (Q : B.Squares) (Q' : C.Squares)

local notation "D" => differentialCoefficient p E
local notation "D'" => differentialCoefficient p E'
local notation "z" => redW (rL Q.parameter)
local notation "Z" => redW (rR Q'.parameter)
local notation "jac" => D Z

include hlam in
theorem overlap_testRow_transition (hz : D z = 1) (hZ : D' Z = 1) (t : N ⟶ Ω) (l : Fin 4) :
    rR₀ (C.testRow t l) = (redW lam * D' z) * rL₀ (B.testRow t l) := by
  let d := Scheme.Hom.universalRelativeDerivation p
  let m := (coordinateNormalProjection j l ≫ t)
  have he₁ : m.app W₀ eL₀ = (rL₀ (B.testRow t l)) • d.d z := by
    refine (chartRestriction_test_spec B hL t l).trans ?_
    have he := (affineReduction_restrict i hL Q.parameter).trans
      (congrArg rL₀ Q.parameter_reduction)
    exact congrArg (fun r => rL₀ (B.testRow t l) • d.d r) he.symm
  have he₂ : m.app W₀ eR₀ = (rR₀ (C.testRow t l)) • d.d Z := by
    refine (chartRestriction_test_spec C hR t l).trans ?_
    have he := (affineReduction_restrict i hR Q'.parameter).trans
      (congrArg rR₀ Q'.parameter_reduction)
    exact congrArg (fun r => rR₀ (C.testRow t l) • d.d r) he.symm
  have h := congrArg (fun x => E' (m.app W₀ x)) (overlap_frame_transition_fibre B C lam hlam)
  rw [he₂, Scheme.Modules.Hom.app_smul, he₁, smul_smul, map_smul, map_smul,
    show E' (d.d Z) = 1 from hZ, smul_eq_mul, mul_one, smul_eq_mul] at h
  change _ = (redW lam * rL₀ (B.testRow t l)) * D' z at h
  exact h.trans (mul_right_comm _ _ _)

theorem overlap_differentialFrame_transition (hz : D z = 1) :
    restrictSection hR₀ ((Scheme.Hom.universalRelativeDerivation p).d (C.parameter Polynomial.X)) =
      jac • restrictSection hL₀ ((Scheme.Hom.universalRelativeDerivation p).d
        (B.parameter Polynomial.X)) := by
  let d := Scheme.Hom.universalRelativeDerivation p
  have heL: z = rL₀ (B.parameter Polynomial.X) :=
    (affineReduction_restrict i hL Q.parameter).trans (congrArg rL₀ Q.parameter_reduction)
  have heR : Z = rR₀ (C.parameter Polynomial.X) :=
    (affineReduction_restrict i hR Q'.parameter).trans (congrArg rR₀ Q'.parameter_reduction)
  change restrictSection hR₀ (d.d (C.parameter Polynomial.X)) =
    jac • restrictSection hL₀ (d.d (B.parameter Polynomial.X))
  refine ((d.d_map (homOfLE hR₀).op _).symm.trans (congrArg d.d heR.symm)).trans ?_
  exact (differential_eq_coefficient_smul p E z hz Z).trans
    (congrArg (jac • ·) ((congrArg d.d heL).trans (d.d_map (homOfLE hL₀).op _)))

include hlam in
/-- The coefficient of an actual divided section discrepancy satisfies the
ring identity used in the characteristic-two carry. -/
theorem dividedCoefficient_identity (l : Fin 4) (q : Γ(Y, W))
    (hq : restrictSection hL (Q.section l) - restrictSection hR (Q'.section l) =
      (2 : ℕ) • (q • eL)) :
    ((rL (Q.a l)) ^ 2 + rL Q.parameter * (rL (Q.b l)) ^ 2) -
      lam * ((rR (Q'.a l)) ^ 2 + rR Q'.parameter * (rR (Q'.b l)) ^ 2) = 2 * q := by
  apply (B.frame_bijective W hL).injective
  change _ • eL = (2 * q) • eL
  have he₁ : restrictSection hL (Q.section l) =
      ((rL (Q.a l)) ^ 2 + rL Q.parameter * (rL (Q.b l)) ^ 2) • eL := by
    rw [ParameterChartLift.Squares.section, restrictSection_smul_eq,
      ParameterChartLift.Squares.coefficient, map_add, map_mul, map_pow, map_pow]
  have he₂ : restrictSection hR (Q'.section l) =
      ((rR (Q'.a l)) ^ 2 + rR Q'.parameter * (rR (Q'.b l)) ^ 2) • eR := by
    rw [ParameterChartLift.Squares.section, restrictSection_smul_eq,
      ParameterChartLift.Squares.coefficient, map_add, map_mul, map_pow, map_pow]
  rw [sub_smul, ← he₁, mul_comm lam, mul_smul, ← hlam, ← he₂, hq,
    two_nsmul, two_mul, add_smul]

variable
  (hz : differentialCoefficient (j ≫ wittProjectiveStructure k) E
    ((i.app (U ⊓ V)).hom (restrictFunction inf_le_left Q.parameter)) = 1)
  (hZ : differentialCoefficient (j ≫ wittProjectiveStructure k) E'
    ((i.app (U ⊓ V)).hom (restrictFunction inf_le_right Q'.parameter)) = 1)
  (hS : ∀ a : Γ(X, i ⁻¹ᵁ (U ⊓ V)), ∃ x y, a = x ^ 2 +
    (i.app (U ⊓ V)).hom (restrictFunction inf_le_left Q.parameter) * y ^ 2)
  [CharP Γ(X, i ⁻¹ᵁ (U ⊓ V)) 2] [IsReduced Γ(X, i ⁻¹ᵁ (U ⊓ V))]
  [SmoothOfRelativeDimension 1 (j ≫ wittProjectiveStructure k)]

include hlam hz hZ hS in
/-- Package the actual square-root lifts, frame changes, divided section
difference, and the restrictions of the two independently chosen
quadratic primitives into the arithmetic overlap lemma. -/
theorem exists_actualOverlap (hred : ExactReductionByTwo redW) (hs : Function.Surjective redW)
    (hu : IsUnit lam) (t : N ⟶ Ω)
    (ρ A : Γ(X, i ⁻¹ᵁ U)) (ρ' A' : Γ(X, i ⁻¹ᵁ V))
    (hmin : ComplementaryMinors B.coordinateRow (dRow (differentialCoefficient p B.differential)
      B.coordinateRow) (B.testRow t) (dRow (differentialCoefficient p B.differential) (B.testRow t)) ρ)
    (hmin' : ComplementaryMinors C.coordinateRow (dRow (differentialCoefficient p C.differential)
      C.coordinateRow) (C.testRow t) (dRow (differentialCoefficient p C.differential) (C.testRow t)) ρ')
    (hA : quadratic B.coordinateRow (B.testRow t) ρ = A ^ 2 + (B.parameter Polynomial.X) *
      rootContraction (B.testRow t) ((i.app U).hom ∘ Q.a) ((i.app U).hom ∘ Q.b) ^ 2)
    (hA' : quadratic C.coordinateRow (C.testRow t) ρ' = A' ^ 2 + (C.parameter Polynomial.X) *
      rootContraction (C.testRow t) ((i.app V).hom ∘ Q'.a) ((i.app V).hom ∘ Q'.b) ^ 2)
    (q : Fin 4 → Γ(Y, W))
    (hq : ∀ l, restrictSection hL (Q.section l) - restrictSection hR (Q'.section l) =
      (2 : ℕ) • (q l • eL)) :
    ∃ O : OverlapData Γ(X, W₀) jac (rL₀ A) (rR₀ A'), O.g = rL₀ ∘ B.testRow t ∧
      O.reduce ∘ O.divided = redW ∘ q := by
  have hD := differentialCoefficient_leibniz p E
  obtain ⟨hDD, hconst⟩ := derivative_properties_of_square_decompositions D hD z hz hS
  have ⟨horth, horth'⟩ := chartRestriction_annihilators B hL Q E hz t
  obtain ⟨O, _, hg, hd⟩ := exists_overlapData_of_lifted_coordinates redW hred hs D D' hD
    (differentialCoefficient_leibniz p E') hDD hconst lam (rL Q.parameter) (rR Q'.parameter)
    (hu.map redW) hz hZ (rL ∘ Q.a) (rL ∘ Q.b) (rR ∘ Q'.a) (rR ∘ Q'.b) q
    (rL₀ ∘ B.coordinateRow) (rL₀ ∘ B.testRow t) (rR₀ ∘ C.coordinateRow) (rR₀ ∘ C.testRow t)
    (overlap_coordinateRow_transition B C lam hlam)
    (overlap_testRow_transition B C lam hlam E E' Q Q' hz hZ t)
    (chartRestriction_coefficients B hL Q) (chartRestriction_coefficients C hR Q')
    horth horth' (rL₀ ρ) (rR₀ ρ') (rL₀ A) (rR₀ A')
    (chartRestriction_minors B hL Q E hz t ρ hmin) (chartRestriction_minors C hR Q' E' hZ t ρ' hmin')
    (chartRestriction_primitive B hL Q t ρ A hA) (chartRestriction_primitive C hR Q' t ρ' A' hA')
    B.pivot B.second B.pivots_ne (chartRestriction_unit_minor B hL Q E hz)
    (fun l => dividedCoefficient_identity B C lam hlam Q Q' l (q l) (hq l))
  exact ⟨O, hg, hd⟩

#print axioms exists_actualOverlap

end HartshorneC.WittCurve
