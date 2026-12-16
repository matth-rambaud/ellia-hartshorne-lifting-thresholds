module

public import HartshorneC.DivisorWittChartRow
public import HartshorneC.DivisorWittAtlasChart
public import HartshorneC.DivisorWittDividedCech
public import HartshorneC.DivisorWittSquareSection
public import HartshorneC.IncidenceWittFrobeniusDerivative

/-! The local square-coordinate lift and the primitive of a dual normal
test on an affine chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ReflexiveModules HartshorneC.Cech

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2] {X Y : Scheme.{u}}
  {i : X ⟶ Y} {j : X ⟶ wittProjectiveSpace k} {M : Y.Modules}

local notation "p" => j ≫ wittProjectiveStructure k
local notation "Ω" => Scheme.Hom.relativeDifferentials p
local notation "L" => coordinateLine j


variable {red : M ⟶ (Scheme.Modules.pushforward i).obj (coordinateLine j)} {U : Y.Opens}

namespace ParameterChartLift

variable (B : ParameterChartLift (k := k) (X := X) (Y := Y) (i := i) (j := j) (M := M) red U)

/-- The coefficients of the homogeneous coordinates in the reduced frame. -/
def coordinateRow : Fin 4 → Γ(X, i ⁻¹ᵁ U) :=
  fun l => ((B.reduced_frame_bijective U le_rfl).surjective
    (restrictSection (le_top : i ⁻¹ᵁ U ≤ ⊤) (coordinateSection j l))).choose

omit [CharP k 2] [PerfectRing k 2] in
theorem coordinateRow_spec (l : Fin 4) :
    restrictSection (le_top : i ⁻¹ᵁ U ≤ ⊤) (coordinateSection j l) =
      B.coordinateRow l • fiberSection red U B.frame := by
  have hh := ((B.reduced_frame_bijective U le_rfl).surjective
    (restrictSection (le_top : i ⁻¹ᵁ U ≤ ⊤) (coordinateSection j l))).choose_spec
  have he : restrictSection (le_rfl : U ≤ U) B.frame = B.frame := by
    change M.presheaf.map (𝟙 (op U)) B.frame = B.frame
    exact Functor.map_id_apply M.presheaf (op U) B.frame
  change B.coordinateRow l • fiberSection red U (restrictSection (le_rfl : U ≤ U) B.frame) = _ at hh
  rw [he] at hh
  exact hh.symm

theorem isUnit_pivot_coordinate : IsUnit (B.coordinateRow B.pivot) :=
  isUnit_iff_exists_inv.mpr ⟨_, (coordinateRow_of_frame j B.pivot B.lies_in_chart
    (fiberSection red U B.frame) B.coordinateRow B.coordinateRow_spec).1⟩

theorem isUnit_coordinate_minor :
    IsUnit (minor B.coordinateRow (dRow (differentialCoefficient p B.differential)
      B.coordinateRow) B.pivot B.second) :=
  isUnit_minor_of_ratio _ (differentialCoefficient_leibniz p B.differential) B.coordinateRow
    B.pivot B.second _ ((coordinateRow_of_frame j B.pivot B.lies_in_chart
      (fiberSection red U B.frame) B.coordinateRow B.coordinateRow_spec).2 B.second)
    B.isUnit_pivot_coordinate B.second_unit

/-- Choices of lifts of the parameter and the square roots on the reduced
chart. -/
structure Squares where
  parameter : Γ(Y, U)
  a : Fin 4 → Γ(Y, U)
  b : Fin 4 → Γ(Y, U)
  parameter_reduction : i.app U parameter = B.parameter Polynomial.X
  square_decomposition : ∀ l, B.coordinateRow l =
    (i.app U (a l)) ^ 2 + i.app U parameter * (i.app U (b l)) ^ 2

omit [CharP k 2] [PerfectRing k 2] in
/-- Choose lifts of the scalar chart data using surjectivity of the actual
affine reduction. -/
theorem nonempty_squares (hs : Function.Surjective (i.app U).hom) :
    Nonempty B.Squares := by
  obtain ⟨z, hz⟩ := hs (B.parameter Polynomial.X)
  choose a₀ b₀ hab using fun l => B.squares (B.coordinateRow l)
  choose a ha using fun l => hs (a₀ l)
  choose b hb using fun l => hs (b₀ l)
  exact ⟨⟨z, a, b, hz, fun l => by rw [hz, ha, hb]; exact hab l⟩⟩

variable {B} (Q : B.Squares)

def Squares.coefficient (l : Fin 4) : Γ(Y, U) := Q.a l ^ 2 + Q.parameter * Q.b l ^ 2

omit [CharP k 2] [PerfectRing k 2] in
theorem Squares.reduce_coefficient (l : Fin 4) : i.app U (Q.coefficient l) = B.coordinateRow l := by
  change (i.app U).hom (Q.a l ^ 2 + Q.parameter * Q.b l ^ 2) = _
  rw [map_add, map_mul, map_pow, map_pow]
  exact (Q.square_decomposition l).symm

def Squares.section (l : Fin 4) : Γ(M, U) := Q.coefficient l • B.frame

theorem Squares.reduce_section (l : Fin 4) :
    fiberSection red U (Q.section l) =
      restrictSection (le_top : i ⁻¹ᵁ U ≤ ⊤) (coordinateSection j l) := by
  rw [Squares.section, fiberSection_smul, Q.reduce_coefficient, B.coordinateRow_spec]

variable (B)

variable [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure k)]
  [SmoothOfRelativeDimension 1 (j ≫ wittProjectiveStructure k)]

local notation "N" => (normalSequence j (wittProjectiveStructure k)).X₃

def testRow (t : N ⟶ Ω) : Fin 4 → Γ(X, i ⁻¹ᵁ U) :=
  fun l => B.differential ((coordinateNormalProjection j l ≫ t).app (i ⁻¹ᵁ U)
    (fiberSection red U B.frame))

omit [CharP k 2] [PerfectRing k 2] [SmoothOfRelativeDimension 1 (j ≫ wittProjectiveStructure k)] in
theorem testRow_spec (t : N ⟶ Ω) (l : Fin 4) :
    (coordinateNormalProjection j l ≫ t).app (i ⁻¹ᵁ U) (fiberSection red U B.frame) =
      B.testRow t l • (Scheme.Hom.universalRelativeDerivation p).d (B.parameter Polynomial.X) := by
  apply B.differential.injective
  change B.testRow t l = _
  rw [map_smul, show B.differential ((Scheme.Hom.universalRelativeDerivation p).d
      (B.parameter Polynomial.X)) = 1 from B.parameter_normalized, smul_eq_mul, mul_one]

theorem testRow_annihilators (t : N ⟶ Ω) :
    dot B.coordinateRow (B.testRow t) = 0 ∧
      dot (dRow (differentialCoefficient p B.differential) B.coordinateRow) (B.testRow t) = 0 :=
  coordinateTest_annihilators j B.pivot B.lies_in_chart B.isAffineOpen_fibre
    (fiberSection red U B.frame) B.coordinateRow B.coordinateRow_spec B.differential
    (B.parameter Polynomial.X) B.parameter_normalized t (B.testRow t) (B.testRow_spec t)

theorem exists_primitive (t : N ⟶ Ω) [CharP Γ(X, i ⁻¹ᵁ U) 2] [IsReduced Γ(X, i ⁻¹ᵁ U)] :
    let D := differentialCoefficient p B.differential
    ∃ ρ A : Γ(X, i ⁻¹ᵁ U), ComplementaryMinors B.coordinateRow (dRow D B.coordinateRow)
        (B.testRow t) (dRow D (B.testRow t)) ρ ∧
      quadratic B.coordinateRow (B.testRow t) ρ = A ^ 2 + (B.parameter Polynomial.X) *
        rootContraction (B.testRow t) ((i.app U).hom ∘ Q.a) ((i.app U).hom ∘ Q.b) ^ 2 := by
  intro D
  have hL := differentialCoefficient_leibniz p B.differential
  obtain ⟨hDD, hconst⟩ := derivative_properties_of_square_decompositions D hL
    (B.parameter Polynomial.X) B.parameter_normalized B.squares
  obtain ⟨hfg, hDfg⟩ := B.testRow_annihilators t
  refine exists_local_quadratic_primitive D hL hDD hconst _ B.coordinateRow (B.testRow t) _ _
    B.parameter_normalized (fun l => ?_) hfg hDfg B.pivot B.second B.pivots_ne
    B.isUnit_coordinate_minor
  exact (Q.square_decomposition l).trans (by rw [Q.parameter_reduction]; rfl)

end ParameterChartLift

#print axioms ParameterChartLift.testRow_annihilators
#print axioms ParameterChartLift.exists_primitive

end HartshorneC.WittCurve
