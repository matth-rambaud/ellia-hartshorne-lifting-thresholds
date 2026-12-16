module

public import HartshorneC.IncidenceGraphChartCoordinates
public import HartshorneC.IncidenceGraphChartFinite
public import HartshorneC.DivisorLegendreDifferentialLocal

/-! The double-cover equation and its Jacobian on the finite product chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph
open HartshorneC.DivisorLegendre (affineOpen affineSlope affine_equation affine_jacobian baseToSections)
open scoped Polynomial TensorProduct

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (param : k)

local notation "q" => frobenius k p param
local notation "S" => product param q
local notation "U" => (finiteProductOpen p param).val
local notation "A" => Γ(S, U)

/-- Pullback of functions from the finite chart of the first factor to the product. -/
def finiteProductPullLeft : Γ((family param).total, affineOpen param) ⟶ A :=
  (pullback.fst (family param).map (family q).map).appLE _ _
    (productSpecOpen_le_fst_preimage _ _ _ _ (affineChart_projection param) (affineChart_projection q))

/-- Pullback of functions from the finite chart of the second factor to the product. -/
def finiteProductPullRight : Γ((family q).total, affineOpen q) ⟶ A :=
  (pullback.snd (family param).map (family q).map).appLE _ _
    (productSpecOpen_le_snd_preimage _ _ _ _ (affineChart_projection param) (affineChart_projection q))

theorem finiteProductPullLeft_x :
    finiteProductPullLeft p param (DivisorLegendre.affineX param) = finiteProductLeft p param (affineX param) :=
  (ConcreteCategory.congr_hom (productSpecRingIso_inv_leftMap _ _ _ _
    (affineChart_projection param) (affineChart_projection q)) (affineX param)).symm

theorem finiteProductPullLeft_y :
    finiteProductPullLeft p param (DivisorLegendre.affineY param) = finiteProductLeft p param (affineY param) :=
  (ConcreteCategory.congr_hom (productSpecRingIso_inv_leftMap _ _ _ _
    (affineChart_projection param) (affineChart_projection q)) (affineY param)).symm

theorem finiteProductPullRight_x :
    finiteProductPullRight p param (DivisorLegendre.affineX q) = finiteProductRight p param (affineX q) :=
  (ConcreteCategory.congr_hom (productSpecRingIso_inv_rightMap _ _ _ _
    (affineChart_projection param) (affineChart_projection q)) (affineX q)).symm

theorem finiteProductPullRight_y :
    finiteProductPullRight p param (DivisorLegendre.affineY q) = finiteProductRight p param (affineY q) :=
  (ConcreteCategory.congr_hom (productSpecRingIso_inv_rightMap _ _ _ _
    (affineChart_projection param) (affineChart_projection q)) (affineY q)).symm

/-- The two factor pullbacks agree on the constants. -/
theorem finiteProductPull_constants :
    baseToSections (family param).map (affineOpen param) ≫ finiteProductPullLeft p param =
      baseToSections (family q).map (affineOpen q) ≫ finiteProductPullRight p param := by
  simp only [baseToSections, finiteProductPullLeft, finiteProductPullRight, Category.assoc,
    Scheme.Hom.appLE_comp_appLE]
  congr 1
  have happ {f g : S ⟶ Spec (.of k)} (hf : f = g)
      (hl : U ≤ f ⁻¹ᵁ ⊤) (hr : U ≤ g ⁻¹ᵁ ⊤) : f.appLE ⊤ U hl = g.appLE ⊤ U hr := by
    subst g
    rfl
  exact happ pullback.condition _ _

/-- The constant functions on the finite product chart. -/
def finiteProductConstants : CommRingCat.of k ⟶ A :=
  baseToSections (family q).map (affineOpen q) ≫ finiteProductPullRight p param

/-- The Legendre cubic of the target as a polynomial over the finite product chart. -/
def finiteProductCubic : A[X] := (OddLegendre.cubic q).map (finiteProductConstants p param).hom

local notation "c" => (finiteProductConstants p param).hom
local notation "z" => finiteProductRight p param (affineX q)
local notation "w" => finiteProductRight p param (affineY q)
local notation "x" => finiteProductLeft p param (affineX param)
local notation "y" => finiteProductLeft p param (affineY param)

private theorem mappedCubic_eval (t : k) (a : A) :
    ((OddLegendre.cubic t).map c).eval a = a ^ 3 - (1 + c t) * a ^ 2 + c t * a := by
  unfold OddLegendre.cubic
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_C, eval_mul, eval_sub, eval_X, eval_one, eval_C]
  ring

theorem finiteProductCubic_eval (a : A) :
    (finiteProductCubic p param).eval a = a ^ 3 - (1 + c q) * a ^ 2 + c q * a :=
  mappedCubic_eval p param q a

theorem finiteProductCubic_derivative_eval (a : A) :
    (finiteProductCubic p param).derivative.eval a =
      3 * a ^ 2 + 2 * (-(1 + c q)) * a + c q := by
  unfold finiteProductCubic OddLegendre.cubic
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_C, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C,
    eval_mul, eval_add, eval_sub, eval_X, eval_zero, eval_one, eval_C]
  ring

/-- The target coordinates satisfy the target's double-cover equation. -/
theorem finiteProductRight_equation :
    w ^ 2 = (finiteProductCubic p param).eval z := by
  have h := congrArg (finiteProductPullRight p param).hom (affine_equation q)
  have hc : (finiteProductPullRight p param).hom
      (DivisorLegendre.constantSection q (affineOpen q) q) = c q := rfl
  rw [finiteProductCubic_eval]
  simpa only [map_sub, map_pow, map_add, map_one, map_mul, map_zero, sub_eq_zero,
    hc, finiteProductPullRight_x,
    finiteProductPullRight_y] using h

/-- The source coordinates satisfy the Legendre equation with the untwisted parameter. -/
theorem finiteProductLeft_equation :
    y ^ 2 = ((OddLegendre.cubic param).map c).eval x := by
  rw [mappedCubic_eval]
  have h := congrArg (finiteProductPullLeft p param).hom (affine_equation param)
  have hc : (finiteProductPullLeft p param).hom
      (DivisorLegendre.constantSection param (affineOpen param) param) = c param := by
    change (baseToSections (family param).map (affineOpen param) ≫
      finiteProductPullLeft p param).hom param = _
    rw [finiteProductPull_constants]
    rfl
  simpa only [map_sub, map_pow, map_add, map_one, map_mul, map_zero, sub_eq_zero,
    hc, finiteProductPullLeft_x, finiteProductPullLeft_y] using h

private theorem legendreEquation_pow {T : Type u} [CommRing T] (C : k →+* T)
    {x₀ y₀ : T} {a : k} (h : y₀ ^ 2 = x₀ ^ 3 - (1 + C a) * x₀ ^ 2 + C a * x₀) :
    (y₀ ^ p) ^ 2 = (x₀ ^ p) ^ 3 - (1 + C (a ^ p)) * (x₀ ^ p) ^ 2 + C (a ^ p) * x₀ ^ p := by
  rcases subsingleton_or_nontrivial T with hA | hA
  · exact hA.elim _ _
  haveI : CharP T p := (C.charP_iff_charP p).mp inferInstance
  have hpow := congrArg (fun a : T => a ^ p) h
  simp only [sub_pow_char, add_pow_char, mul_pow, one_pow, ← map_pow] at hpow
  rw [pow_right_comm y₀ p 2, pow_right_comm x₀ p 3, pow_right_comm x₀ p 2]
  exact hpow

/-- The relative Frobenius powers of the source coordinates satisfy the target equation. -/
theorem finiteProductLeft_pow_equation :
    (y ^ p) ^ 2 = (finiteProductCubic p param).eval (x ^ p) := by
  rw [finiteProductCubic_eval]
  exact legendreEquation_pow p c ((finiteProductLeft_equation p param).trans (mappedCubic_eval p param param x))

/-- The smooth target chart gives the unit-ideal Jacobian of the product double cover. -/
theorem finiteProduct_jacobian (hΔ : IsUnit (curve q).Δ) :
    Ideal.span ({2 * w, (finiteProductCubic p param).derivative.eval z} : Set A) = ⊤ := by
  let r := (finiteProductPullRight p param).hom
  have h := congrArg (Ideal.map r) (affine_jacobian q hΔ)
  simp only [Ideal.map_span, Set.image_pair, Ideal.map_top, map_neg, map_mul, map_ofNat] at h
  have hs : r (affineSlope q) = (finiteProductCubic p param).derivative.eval z := by
    rw [affineSlope, finiteProductCubic_derivative_eval]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one]
    rw [show r (DivisorLegendre.affineX q) = z from finiteProductPullRight_x p param]
    rfl
  rw [hs, show r (DivisorLegendre.affineY q) = w from finiteProductPullRight_y p param] at h
  rwa [Set.pair_comm, Ideal.span_pair_neg] at h

#print axioms finiteProductRight_equation
#print axioms finiteProductLeft_equation
#print axioms finiteProductLeft_pow_equation
#print axioms finiteProduct_jacobian

end HartshorneC.IncidenceGraphChart
