module

public import HartshorneC.IncidenceGraphChartFinite

/-! A rational point off the zero loci of both finite graph differences. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HartshorneC.IncidenceLegendre
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass (algebraMap_coordinateRing)
open scoped Polynomial Polynomial.Bivariate

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k]

private theorem affinePoint_relation (param a b : k)
    (h : b ^ 2 = a * (a - 1) * (a - param)) :
    (curve param).toAffine.polynomial.eval₂ (Polynomial.evalRingHom a) b = 0 := by
  rw [affine_polynomial]
  simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.coe_evalRingHom, OddLegendre.cubic, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    sub_eq_zero] using h

private def affinePoint (param a b : k) (h : b ^ 2 = a * (a - 1) * (a - param)) :
    affineRing param ⟶ CommRingCat.of k :=
  CommRingCat.ofHom (AdjoinRoot.lift (Polynomial.evalRingHom a) b (affinePoint_relation param a b h))

private theorem affinePoint_x (param a b : k) (h) :
    affinePoint param a b h (affineX param) = a := by
  change AdjoinRoot.lift _ _ (affinePoint_relation param a b h) (AdjoinRoot.of _ Polynomial.X) = _
  rw [AdjoinRoot.lift_of, Polynomial.coe_evalRingHom, Polynomial.eval_X]

private theorem affinePoint_y (param a b : k) (h) :
    affinePoint param a b h (affineY param) = b :=
  AdjoinRoot.lift_root (affinePoint_relation param a b h)

private theorem affinePoint_constants (param a b : k) (h) :
    algMap k (affineRing param) ≫ affinePoint param a b h = 𝟙 _ := by
  ext c
  change affinePoint param a b h (algebraMap k (curve param).toAffine.CoordinateRing c) = c
  rw [algebraMap_coordinateRing, AdjoinRoot.mk_C]
  change AdjoinRoot.lift _ _ (affinePoint_relation param a b h) (AdjoinRoot.of _ (Polynomial.C c)) = _
  rw [AdjoinRoot.lift_of, Polynomial.coe_evalRingHom, Polynomial.eval_C]

variable (p : ℕ) [Fact p.Prime] [CharP k p] (param : k)

local notation "q" => frobenius k p param

private theorem finiteProduct_coordinates_nonzero [IsAlgClosed k] :
    (finiteProductRight p param (affineX q) - finiteProductLeft p param (affineX param) ^ p ≠ 0 ∧
      finiteProductRight p param (affineY q) - finiteProductLeft p param (affineY param) ^ p ≠ 0) ∧
      finiteProductRight p param (affineX q) ≠ 0 ∧ finiteProductRight p param (affineY q) ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, q} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a * (a - 1) * (a - q)) (by decide : 0 < 2)
  have hb₀ : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hb
    exact (mul_ne_zero (mul_ne_zero ha.1 (sub_ne_zero.mpr ha.2.1)) (sub_ne_zero.mpr ha.2.2)) hb.symm
  have hzero : (0 : k) ^ 2 = 0 * (0 - 1) * (0 - param) := by simp
  let f := affinePoint param 0 0 hzero
  let g := affinePoint q a b hb
  have hfg : algMap k (affineRing param) ≫ f = algMap k (affineRing q) ≫ g := by
    rw [affinePoint_constants, affinePoint_constants]
  let P := CommRingCat.isPushout_tensorProduct k (affineRing param) (affineRing q)
  let e := (finiteProductRingIso p param).hom ≫ P.desc f g hfg
  have eL (r : affineRing param) : e (finiteProductLeft p param r) = f r := by
    change ((leftMap k _ _ ≫ (finiteProductRingIso p param).inv) ≫ e) r = _
    rw [Category.assoc, show e = _ from rfl, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom (P.inl_desc f g hfg) r
  have eR (r : affineRing q) : e (finiteProductRight p param r) = g r := by
    change ((rightMap k _ _ ≫ (finiteProductRingIso p param).inv) ≫ e) r = _
    rw [Category.assoc, show e = _ from rfl, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom (P.inr_desc f g hfg) r
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have hh := congrArg e.hom h
    have hf : f (affineX param) = 0 := affinePoint_x param 0 0 hzero
    have hg : g (affineX q) = a := affinePoint_x q a b hb
    apply ha.1
    simpa only [map_sub, map_pow, map_zero, eL, eR, hf, hg,
      zero_pow (Fact.out : p.Prime).ne_zero, sub_zero] using hh
  · intro h
    have hh := congrArg e.hom h
    have hf : f (affineY param) = 0 := affinePoint_y param 0 0 hzero
    have hg : g (affineY q) = b := affinePoint_y q a b hb
    apply hb₀
    simpa only [map_sub, map_pow, map_zero, eL, eR, hf, hg,
      zero_pow (Fact.out : p.Prime).ne_zero, sub_zero] using hh
  · intro h
    have hh := congrArg e.hom h
    have hg : g (affineX q) = a := affinePoint_x q a b hb
    exact ha.1 (by simpa only [map_zero, eR, hg] using hh)
  · intro h
    have hh := congrArg e.hom h
    have hg : g (affineY q) = b := affinePoint_y q a b hb
    exact hb₀ (by simpa only [map_zero, eR, hg] using hh)

/-- Both coordinate differences of the relative Frobenius graph are nonzero functions. -/
theorem finiteProduct_diff_ne_zero [IsAlgClosed k] :
    finiteProductRight p param (affineX q) - finiteProductLeft p param (affineX param) ^ p ≠ 0 ∧
      finiteProductRight p param (affineY q) - finiteProductLeft p param (affineY param) ^ p ≠ 0 :=
  (finiteProduct_coordinates_nonzero p param).1

/-- The target's horizontal coordinate is nonzero as a function on the finite product. -/
theorem finiteProductRight_x_ne_zero [IsAlgClosed k] :
    finiteProductRight p param (affineX q) ≠ 0 :=
  (finiteProduct_coordinates_nonzero p param).2.1

/-- The target's vertical coordinate is nonzero as a function on the finite product. -/
theorem finiteProductRight_y_ne_zero [IsAlgClosed k] :
    finiteProductRight p param (affineY q) ≠ 0 :=
  (finiteProduct_coordinates_nonzero p param).2.2

/-- The source's horizontal coordinate is nonzero as a function on the finite product. -/
theorem finiteProductLeft_x_ne_zero : finiteProductLeft p param (affineX param) ≠ 0 := by
  have h₁ : (0 : k) ^ 2 = 1 * (1 - 1) * (1 - param) := by simp
  have h₀ : (0 : k) ^ 2 = 0 * (0 - 1) * (0 - q) := by simp
  let f := affinePoint param 1 0 h₁
  let g := affinePoint q 0 0 h₀
  have hfg : algMap k (affineRing param) ≫ f = algMap k (affineRing q) ≫ g := by
    rw [affinePoint_constants, affinePoint_constants]
  let P := CommRingCat.isPushout_tensorProduct k (affineRing param) (affineRing q)
  let e := (finiteProductRingIso p param).hom ≫ P.desc f g hfg
  have hread : e (finiteProductLeft p param (affineX param)) = 1 := by
    change ((leftMap k _ _ ≫ (finiteProductRingIso p param).inv) ≫ e) (affineX param) = _
    rw [Category.assoc, show e = _ from rfl, Iso.inv_hom_id_assoc]
    exact (ConcreteCategory.congr_hom (P.inl_desc f g hfg) (affineX param)).trans
      (affinePoint_x param 1 0 h₁)
  intro h
  rw [h, map_zero] at hread
  exact zero_ne_one hread

#print axioms finiteProduct_diff_ne_zero
#print axioms finiteProductRight_x_ne_zero
#print axioms finiteProductRight_y_ne_zero
#print axioms finiteProductLeft_x_ne_zero

end HartshorneC.IncidenceGraphChart
