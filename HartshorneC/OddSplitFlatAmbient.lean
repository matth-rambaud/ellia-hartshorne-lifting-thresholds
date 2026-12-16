module

public import HartshorneC.OddSplitFlat
public import StacksFrontier.AlgebraicGeometry.Scheme.Immersion.FibreIdealSheaf

/-!
# Affine intersections for a closed subscheme flat over the base
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

/-- Over a closed point of an affine base, the defining ideal of a flat
closed subscheme meets the fibre ideal in their product on each chart. -/
theorem inf_ker_fiberι_eq_mul_of_flat {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (g : Y ⟶ Spec R) (t : Spec R) (ht : IsClosed ({t} : Set (Spec R)))
    (J : Y.IdealSheafData) [Flat (J.subschemeι ≫ g)] (U : Y.affineOpens) :
    J.ideal U ⊓ RingHom.ker ((g.fiberι t).app U.val).hom =
      J.ideal U * RingHom.ker ((g.fiberι t).app U.val).hom := by
  let j := J.subschemeι
  let V := j ⁻¹ᵁ U.val
  let A := Γ(Spec R, ⊤)
  let B := Γ(Y, U.val)
  let C := Γ(J.subscheme, V)
  let q := g.appLE ⊤ U.val (by simp)
  let s := (j ≫ g).appLE ⊤ V (by simp)
  let p := j.app U.val
  have hqp : q ≫ p = s := by
    unfold q p s
    rw [j.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  let _ : Algebra A B := q.hom.toAlgebra
  let _ : Algebra A C := s.hom.toAlgebra
  have hc : Module.Flat A C := by
    exact Flat.flat_appLE (j ≫ g) (isAffineOpen_top _) (U.property.preimage j) (by simp)
  have hp : RingHom.ker p.hom = J.ideal U := (j.ker_apply U).symm.trans
    (congrArg (fun I : Y.IdealSheafData => I.ideal U) J.ker_subschemeι)
  let ep := RingHom.quotientKerEquivOfSurjective (j.app_surjective U.val U.property)
  let e : (B ⧸ J.ideal U) ≃+* C := (Ideal.quotEquivOfEq hp.symm).trans ep
  have he (a : A) : e (algebraMap A (B ⧸ J.ideal U) a) = algebraMap A C a := by
    change e (Ideal.Quotient.mk _ (q.hom a)) = s.hom a
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    exact congrArg (fun m : A ⟶ C => m.hom a) hqp
  let e' : (B ⧸ J.ideal U) ≃ₐ[A] C := AlgEquiv.ofCommutes e he
  have hf : Module.Flat A (B ⧸ J.ideal U) := Module.Flat.of_linearEquiv e'.toLinearEquiv
  let P : Ideal A := t.asIdeal.map (Scheme.ΓSpecIso R).inv.hom
  have : IsClosedImmersion ((Spec R).fromSpecResidueField t) :=
    isClosed_singleton_iff_isClosedImmersion.mp ht
  have : IsClosedImmersion (g.fiberι t) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst g ((Spec R).fromSpecResidueField t)))
  have hr : RingHom.ker ((g.fiberι t).app U.val).hom = P.map (algebraMap A B) := by
    rw [← (g.fiberι t).ker_apply U, Stacks.IdealSheaf.ker_fiberι g t ht,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map]
    congr 1
  rw [hr]
  exact inf_map_eq_mul_of_flat_quotient P (J.ideal U)

/-- A square-zero point ideal on the affine base gives a square-zero
fibre ideal on the total space. -/
theorem squareZero_fiberIdeal_of_point_squareZero {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (g : Y ⟶ Spec R) (t : Spec R) (ht : IsClosed ({t} : Set (Spec R)))
    (ht₂ : t.asIdeal ^ 2 = ⊥) : (g.fiberι t).ker ^ 2 = ⊥ := by
  rw [Stacks.IdealSheaf.ker_fiberι g t ht]
  apply Scheme.IdealSheafData.ext
  funext U
  change ((Scheme.IdealSheafData.ofIdealTop _).ideal U) ^ 2 = ⊥
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map,
    ← Ideal.map_pow, ht₂, Ideal.map_bot]

#print axioms inf_ker_fiberι_eq_mul_of_flat
#print axioms squareZero_fiberIdeal_of_point_squareZero

end HartshorneC.OddSplit
