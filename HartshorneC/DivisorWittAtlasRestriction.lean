module

public import HartshorneC.DivisorWittAtlas
public import HartshorneC.IncidenceWittFrobeniusChart

/-! The local primitive and square-coordinate lift restricted to an affine
overlap. The original chosen roots remain the roots used on the overlap. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules HartshorneC.Cech

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

/-- Complementary-minor identities commute with scalar restriction. -/
theorem ComplementaryMinors.map {R S : Type u} [CommRing R] [CommRing S]
    (m : R →+* S) {f df g dg : Fin 4 → R} {ρ : R}
    (h : ComplementaryMinors f df g dg ρ) :
    ComplementaryMinors (m ∘ f) (m ∘ df) (m ∘ g) (m ∘ dg) (m ρ) := by
  constructor
  · simpa only [minor, Function.comp_apply, map_sub, map_mul] using congrArg m h.minor01
  · simpa only [minor, Function.comp_apply, map_sub, map_mul, map_neg] using congrArg m h.minor02
  · simpa only [minor, Function.comp_apply, map_sub, map_mul] using congrArg m h.minor03
  · simpa only [minor, Function.comp_apply, map_sub, map_mul] using congrArg m h.minor12
  · simpa only [minor, Function.comp_apply, map_sub, map_mul, map_neg] using congrArg m h.minor13
  · simpa only [minor, Function.comp_apply, map_sub, map_mul] using congrArg m h.minor23

theorem fiberSection_restrict {X Y : Scheme.{u}} {i : X ⟶ Y} {L : X.Modules} {M : Y.Modules}
    (red : M ⟶ (Scheme.Modules.pushforward i).obj L) {W U : Y.Opens} (h : W ≤ U) (x : Γ(M, U)) :
    fiberSection red W (restrictSection h x) =
      restrictSection (i.preimage_mono h) (fiberSection red U x) :=
  red.app_presheaf_map (homOfLE h) x

theorem affineReduction_restrict {X Y : Scheme.{u}} (i : X ⟶ Y) {W U : Y.Opens} (h : W ≤ U)
    (x : Γ(Y, U)) :
    i.app W (restrictFunction h x) = restrictFunction (i.preimage_mono h) (i.app U x) :=
  ConcreteCategory.congr_hom (i.naturality (homOfLE h).op) x

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2] {X Y : Scheme.{u}}
  {i : X ⟶ Y} {j : X ⟶ wittProjectiveSpace k} {M : Y.Modules}
  [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure k)]

local notation "p" => j ≫ wittProjectiveStructure k
local notation "Ω" => Scheme.Hom.relativeDifferentials p
local notation "L" => coordinateLine j
local notation "N" => (normalSequence j (wittProjectiveStructure k)).X₃

variable {red : M ⟶ (Scheme.Modules.pushforward i).obj (coordinateLine j)} {W U : Y.Opens}
  (B : ParameterChartLift (k := k) (X := X) (Y := Y) (i := i) (j := j) (M := M) red U) (h : W ≤ U)

local notation "res₀" => restrictFunction (i.preimage_mono h)
local notation "res₁" => restrictFunction h
local notation "red₀" => (i.app U).hom
local notation "red₁" => (i.app W).hom

/-- Restricting the two parameter primitives requires only the normalized
frame on the overlap, obtained from the restricted étale parameter. -/
theorem chartRestriction_frame_and_squares (hW : IsAffineOpen (i ⁻¹ᵁ W))
    (Q : B.Squares) :
    ∃ E : Γ(Ω, i ⁻¹ᵁ W) ≃ₗ[Γ(X, i ⁻¹ᵁ W)] Γ(X, i ⁻¹ᵁ W),
      differentialCoefficient p E (red₁ (res₁ Q.parameter)) = 1 ∧
      ∀ a : Γ(X, i ⁻¹ᵁ W), ∃ x y, a = x ^ 2 + red₁ (res₁ Q.parameter) * y ^ 2 := by
  obtain ⟨E, hz, hs⟩ := exists_restricted_etale_parameter_frame_and_squares p B.isAffineOpen_fibre
    hW (i.preimage_mono h) B.parameter B.parameter_etale
  have he : red₁ (res₁ Q.parameter) = res₀ (B.parameter Polynomial.X) :=
    (affineReduction_restrict i h Q.parameter).trans (congrArg res₀ Q.parameter_reduction)
  rw [← he] at hz hs
  exact ⟨E, hz, hs⟩

theorem chartRestriction_coefficients (Q : B.Squares) (l : Fin 4) :
    (res₀ (B.coordinateRow l)) = red₁ (res₁ (Q.a l)) ^ 2 +
      red₁ (res₁ Q.parameter) * red₁ (res₁ (Q.b l)) ^ 2 := by
  rw [Q.square_decomposition, map_add, map_mul, map_pow, map_pow]
  exact congrArg₂ (· + ·)
    (congrArg (· ^ 2) (affineReduction_restrict i h (Q.a l)).symm)
    (congrArg₂ (· * ·) (affineReduction_restrict i h Q.parameter).symm
      (congrArg (· ^ 2) (affineReduction_restrict i h (Q.b l)).symm))

theorem chartRestriction_test_spec (t : N ⟶ Ω) (l : Fin 4) :
    (coordinateNormalProjection j l ≫ t).app (i ⁻¹ᵁ W)
        (fiberSection red W (restrictSection h B.frame)) =
      (res₀ (B.testRow t l)) •
        (Scheme.Hom.universalRelativeDerivation p).d (res₀ (B.parameter Polynomial.X)) := by
  rw [fiberSection_restrict]
  refine ((coordinateNormalProjection j l ≫ t).app_presheaf_map
    (homOfLE (i.preimage_mono h)) _).trans ?_
  rw [B.testRow_spec]
  refine (restrictSection_smul_eq _ _ _).trans ?_
  exact congrArg (res₀ (B.testRow t l) • ·)
    ((Scheme.Hom.universalRelativeDerivation p).d_map (homOfLE (i.preimage_mono h)).op _).symm

theorem chartRestriction_coordinate_spec (l : Fin 4) :
    restrictSection (le_top : i ⁻¹ᵁ W ≤ ⊤) (coordinateSection j l) =
      (res₀ (B.coordinateRow l)) • fiberSection red W (restrictSection h B.frame) := by
  rw [fiberSection_restrict, ← restrictSection_smul_eq, ← B.coordinateRow_spec]
  exact (restrictSection_comp (i.preimage_mono h) le_top _).symm

variable (Q : B.Squares)
  (E : Γ(Scheme.Hom.relativeDifferentials (j ≫ wittProjectiveStructure k), i ⁻¹ᵁ W)
    ≃ₗ[Γ(X, i ⁻¹ᵁ W)] Γ(X, i ⁻¹ᵁ W))
  (hz : differentialCoefficient (j ≫ wittProjectiveStructure k) E
    ((i.app W).hom (restrictFunction h Q.parameter)) = 1)

local notation "D₀" => differentialCoefficient p B.differential
local notation "D₁" => differentialCoefficient p E

include hz in
theorem chartRestriction_derivative (a : Γ(X, i ⁻¹ᵁ U)) : D₁ (res₀ a) = res₀ (D₀ a) := by
  apply differentialCoefficient_restrict p (i.preimage_mono h) B.differential E
    (B.parameter Polynomial.X) B.parameter_normalized
  rw [← Q.parameter_reduction, ← affineReduction_restrict]
  exact hz

include hz in
theorem chartRestriction_unit_minor :
    IsUnit (minor (res₀ ∘ B.coordinateRow) (dRow D₁ (res₀ ∘ B.coordinateRow)) B.pivot B.second) := by
  have hM := B.isUnit_coordinate_minor.map res₀
  simpa only [minor, dRow, Function.comp_apply, map_sub, map_mul,
    chartRestriction_derivative B h Q E hz] using hM

include hz in
theorem chartRestriction_annihilators [SmoothOfRelativeDimension 1 p] (t : N ⟶ Ω) :
    dot (res₀ ∘ B.coordinateRow) (res₀ ∘ B.testRow t) = 0 ∧
      dot (dRow D₁ (res₀ ∘ B.coordinateRow)) (res₀ ∘ B.testRow t) = 0 := by
  obtain ⟨h₁, h₂⟩ := B.testRow_annihilators t
  exact ⟨by simpa only [dot, Function.comp_apply, map_mul, map_add, map_zero] using congrArg res₀ h₁,
    by simpa only [dot, dRow, Function.comp_apply, map_mul, map_add, map_zero,
      chartRestriction_derivative B h Q E hz] using congrArg res₀ h₂⟩

include hz in
theorem chartRestriction_minors (t : N ⟶ Ω) (ρ : Γ(X, i ⁻¹ᵁ U))
    (hρ : ComplementaryMinors B.coordinateRow (dRow D₀ B.coordinateRow)
      (B.testRow t) (dRow D₀ (B.testRow t)) ρ) :
    ComplementaryMinors (res₀ ∘ B.coordinateRow) (dRow D₁ (res₀ ∘ B.coordinateRow))
      (res₀ ∘ B.testRow t) (dRow D₁ (res₀ ∘ B.testRow t)) (res₀ ρ) := by
  have he (f : Fin 4 → Γ(X, i ⁻¹ᵁ U)) : dRow D₁ (res₀ ∘ f) = res₀ ∘ dRow D₀ f :=
    funext fun l => chartRestriction_derivative B h Q E hz (f l)
  rw [he, he]
  exact hρ.map res₀

theorem chartRestriction_primitive (t : N ⟶ Ω) (ρ A : Γ(X, i ⁻¹ᵁ U))
    (hA : quadratic B.coordinateRow (B.testRow t) ρ = A ^ 2 + (B.parameter Polynomial.X) *
      rootContraction (B.testRow t) (red₀ ∘ Q.a) (red₀ ∘ Q.b) ^ 2) :
    quadratic (res₀ ∘ B.coordinateRow) (res₀ ∘ B.testRow t) (res₀ ρ) =
      (res₀ A) ^ 2 + red₁ (res₁ Q.parameter) *
        rootContraction (res₀ ∘ B.testRow t) (red₁ ∘ res₁ ∘ Q.a) (red₁ ∘ res₁ ∘ Q.b) ^ 2 := by
  have hhe (c : Γ(Y, U)) : res₀ (red₀ c) = red₁ (res₁ c) :=
    (affineReduction_restrict i h c).symm
  have hpar : res₀ (B.parameter Polynomial.X) = red₁ (res₁ Q.parameter) :=
    (congrArg res₀ Q.parameter_reduction).symm.trans (hhe Q.parameter)
  simpa only [quadratic, pairSum, rowProduct, rootContraction, dot, Function.comp_apply,
    map_add, map_mul, map_pow, hhe, hpar] using congrArg res₀ hA

#print axioms chartRestriction_frame_and_squares
#print axioms chartRestriction_minors
#print axioms chartRestriction_primitive

end HartshorneC.WittCurve
