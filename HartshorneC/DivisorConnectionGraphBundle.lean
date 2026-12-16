module

public import HartshorneC.DivisorConnectionGenericInjective
public import HartshorneC.IncidenceGraphFrame

/-!
# Connection criterion for the actual Frobenius graph difference bundle

The Cartier equations for the graph and the infinity fibre determine the
frames of `frobeniusGraphDifference`. Their transition functions are the
ratios of their rational Cartier equations. Thus a single rational form
with the required regular differences on an affine cover gives the desired
`ModuleConnection` on the same line bundle used in the lifting obstruction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph HartshorneC.IncidenceGraphTwist
open HartshorneC.IncidenceGraphFrame
open Stacks.SheafOfModules (generatorRestrict generatorRatioUnit generatorRatioUnit_val generatorRatio_spec)
open scoped KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section CartierEquation

variable {X : Scheme.{u}} [IsIntegral X] {D : X.IdealSheafData} {U : X.affineOpens}

/-- The rational function given by a regular principal equation on a nonempty affine chart. -/
abbrev equationInFunctionField (a : LocalEquation D U) (hne : Nonempty U.val) : X.functionField :=
  letI := hne
  X.germToFunctionField U.val a.equation

theorem equationInFunctionField_ne_zero (a : LocalEquation D U) (hne : Nonempty U.val) :
    equationInFunctionField a hne ≠ 0 := by
  let := hne
  have : Nontrivial Γ(X, U.val) := (X.germToFunctionField U.val).hom.domain_nontrivial
  exact map_ne_zero_of_mem_nonZeroDivisors (X.germToFunctionField U.val).hom
    (X.germToFunctionField_injective U.val) a.regular

theorem equationInFunctionField_restrict (a : LocalEquation D U) (hne : Nonempty U.val)
    {V : X.Opens} (h : V ≤ U.val) (hneV : Nonempty V) :
    (letI := hneV; X.germToFunctionField V (a.restrictSection h)) = equationInFunctionField a hne := by
  let := hneV
  have hy : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hneV)
  exact X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) hy a.equation

end CartierEquation

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
  (hp₂ : p ≠ 2) (param : k) (h₀ : param ≠ 0) (h₁ : param ≠ 1)

local notation "X₀" => product param (frobenius k p param)
local notation "f₀" => productProjection param (frobenius k p param)
local notation "IΓ" => Scheme.Hom.ker (relativeFrobeniusGraph p k param)
local notation "IB" => boundary param (frobenius k p param)
local notation "L" => frobeniusGraphDifference p k hp₂ param h₀ h₁

/-- Cartier equations on an affine chart give a local frame of the
Frobenius graph difference. -/
def frobeniusDifferenceLocalFrame {U : (X₀).affineOpens}
    (a : LocalEquation IΓ U) (b : LocalEquation IB U) : LocalFrame L U.val where
  section' := (graphDifferenceFrame p k hp₂ param h₀ h₁ a b).val
  bijective := graphDifferenceFrame_generates p k hp₂ param h₀ h₁ a b

/-- The actual graph difference has a connection when the logarithmic poles
of a rational form are given by the graph-minus-boundary equations. -/
def frobeniusDifferenceConnectionOfRationalForms [IsIntegral (X₀)] [Smooth f₀]
    {ι : Type v} (U : ι → (X₀).affineOpens) (hcover : (⨆ i, (U i).val) = ⊤)
    (hne : ∀ i, Nonempty (U i).val)
    (a : ∀ i, LocalEquation IΓ (U i)) (b : ∀ i, LocalEquation IB (U i))
    (alpha : letI := genericSpecAlgebra f₀; Ω[(X₀).functionField⁄k])
    (beta : ∀ i, (relativeDifferentials f₀).val.obj (op (U i).val))
    (hmodel : letI := genericSpecAlgebra f₀
      ∀ i, genericForm f₀ (U i).val (hne i) (beta i) = alpha -
        rationalDlog (KaehlerDifferential.D k (X₀).functionField)
          (equationInFunctionField (a i) (hne i) / equationInFunctionField (b i) (hne i))) :
    ModuleConnection f₀ L := by
  letI := genericSpecAlgebra f₀
  let K := (X₀).functionField
  let O : ι → (X₀).Opens := fun i => (U i).val
  let hmem (i : ι) : genericPoint (X₀) ∈ O i :=
    ((genericPoint_spec (X₀)).mem_open_set_iff (O i).isOpen).mpr (by simpa using hne i)
  let hij (i j : ι) : Nonempty ↥(O i ⊓ O j) := ⟨⟨genericPoint (X₀), hmem i, hmem j⟩⟩
  let s := fun i => graphDifferenceFrame p k hp₂ param h₀ h₁ (a i) (b i)
  let e := fun i => frobeniusDifferenceLocalFrame p k hp₂ param h₀ h₁ (a i) (b i)
  let l : ι → Kˣ := fun i => Units.mk0
    (equationInFunctionField (a i) (hne i) / equationInFunctionField (b i) (hne i))
    (div_ne_zero (equationInFunctionField_ne_zero (a i) (hne i)) (equationInFunctionField_ne_zero (b i) (hne i)))
  let g (i j : ι) : Γ(X₀, O i ⊓ O j)ˣ := generatorRatioUnit L (O i ⊓ O j)
    (generatorRestrict L inf_le_left (s i)) (generatorRestrict L inf_le_right (s j))
  refine moduleConnectionOfRationalForms f₀ L _ (smoothGenericDifferentialReading f₀) O hcover
    hne hij e l g alpha beta ?_ ?_ hmodel
  · intro i j
    let si := generatorRestrict L (inf_le_left : O i ⊓ O j ≤ O i) (s i)
    let sj := generatorRestrict L (inf_le_right : O i ⊓ O j ≤ O j) (s j)
    change sj.val = (generatorRatioUnit L _ si sj).val • si.val
    rw [generatorRatioUnit_val]
    exact generatorRatio_spec L _ si sj
  · intro i j
    let V := O i ⊓ O j
    let phi : Γ(X₀, V) →+* K := (@Scheme.germToFunctionField (X₀) _ V (hij i j)).hom
    have hphi : Function.Injective phi :=
      @Scheme.germToFunctionField_injective (X₀) _ V (hij i j)
    change phi (transitionScalar (generatorRestrict L (inf_le_left : V ≤ O i) (s i))
      (generatorRestrict L (inf_le_right : V ≤ O j) (s j))) = (l i : K) / (l j : K)
    rw [graphDifferenceFrame_transition_eq_div p k hp₂ param h₀ h₁ (a i) (b i) (a j) (b j)
      inf_le_left inf_le_right phi hphi]
    have ha {D : (X₀).IdealSheafData} (n : ι) (c : LocalEquation D (U n)) (h : V ≤ O n) :
        phi (c.restrictSection h) = equationInFunctionField c (hne n) :=
      equationInFunctionField_restrict c (hne n) h (hij i j)
    rw [ha i (a i) inf_le_left, ha i (b i) inf_le_left,
      ha j (a j) inf_le_right, ha j (b j) inf_le_right]
    rfl

/-- It suffices to find compatible Cartier equations and a regular form on
some affine neighborhood of each point. The rational form is fixed once for
the whole product. -/
def frobeniusDifferenceConnectionOfPointwiseForms [IsIntegral (X₀)] [Smooth f₀]
    (alpha : letI := genericSpecAlgebra f₀; Ω[(X₀).functionField⁄k])
    (hregular : letI := genericSpecAlgebra f₀
      ∀ x : (X₀), ∃ (U : (X₀).affineOpens) (hx : x ∈ U.val)
        (a : LocalEquation IΓ U) (b : LocalEquation IB U)
        (beta : (relativeDifferentials f₀).val.obj (op U.val)),
        let hn : Nonempty U.val := ⟨⟨x, hx⟩⟩
        genericForm f₀ U.val hn beta = alpha -
          rationalDlog (KaehlerDifferential.D k (X₀).functionField)
            (equationInFunctionField a hn / equationInFunctionField b hn)) :
    ModuleConnection f₀ L := by
  choose U hx a b beta hbeta using hregular
  have hcover : (⨆ i : (X₀), (U i).val) = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  exact frobeniusDifferenceConnectionOfRationalForms p k hp₂ param h₀ h₁ U hcover
    (fun x => ⟨⟨x, hx x⟩⟩) a b alpha beta hbeta

#print axioms frobeniusDifferenceConnectionOfRationalForms
#print axioms frobeniusDifferenceConnectionOfPointwiseForms

end HartshorneC.DivisorConnection
