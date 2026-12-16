module

public import HartshorneC.OddSplitTransfer
public import HartshorneC.PinchSurfaceCartier

/-! Flat ambient lifts along general surjective residue maps. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors

namespace HartshorneC.OddSplit

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {R S : CommRingCat} {Y Y₀ : Scheme} {g : Y ⟶ Spec R}
  {g₀ : Y₀ ⟶ Spec S} {r : Y₀ ⟶ Y} {q : R ⟶ S}
  (h : IsPullback r g₀ g (Spec.map q)) (hq : Function.Surjective q.hom)

include h hq in
theorem ker_specialization :
    r.ker = Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker q.hom).map ((Scheme.ΓSpecIso R).inv ≫ g.appTop).hom) := by
  have : IsClosedImmersion (Spec.map q) := IsClosedImmersion.spec_of_surjective _ hq
  rw [cartier_ker_eq_comap h, Scheme.ker_of_isAffine, Stacks.IdealSheaf.ker_appTop_specMap,
    Stacks.IdealSheaf.comap_ofIdealTop, Ideal.map_map, CommRingCat.hom_comp]

include h hq in
theorem squareZero_specialization (hsq : RingHom.ker q.hom ^ 2 = ⊥) :
    r.ker ^ 2 = ⊥ := by
  rw [ker_specialization h hq]
  apply Scheme.IdealSheafData.ext
  funext U
  change ((Scheme.IdealSheafData.ofIdealTop _).ideal U) ^ 2 = ⊥
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map,
    ← Ideal.map_pow, hsq, Ideal.map_bot]

include h hq in
theorem inf_ker_specialization_eq_mul [IsClosedImmersion r] (J : Y.IdealSheafData)
    [Flat (J.subschemeι ≫ g)] (U : Y.affineOpens) :
    J.ideal U ⊓ RingHom.ker (r.app U.val).hom =
      J.ideal U * RingHom.ker (r.app U.val).hom := by
  let P := (RingHom.ker q.hom).map (Scheme.ΓSpecIso R).inv.hom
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
  have hr : RingHom.ker (r.app U.val).hom = P.map (algebraMap A B) := by
    rw [← r.ker_apply U, ker_specialization h hq,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map]
    unfold P
    rw [Ideal.map_map]
    congr 1
  rw [hr]
  exact inf_map_eq_mul_of_flat_quotient P (J.ideal U)

include h hq in
theorem intrinsic_section_of_flat_specialization [IsClosedImmersion r]
    (J : Y.IdealSheafData) [Flat (J.subschemeι ≫ g)] :
    let E := J.comap r
    ∃ σ : closedConormal E.subschemeι ⟶ closedConormal (E.subschemeι ≫ r),
      σ ≫ intrinsicConormalReduction r E = 𝟙 _ :=
  (conormalReduction_splits_iff r (J.comap r)).mp
    (exists_conormalReduction_section_of_intersection r J
      (inf_ker_specialization_eq_mul h hq J))

#print axioms intrinsic_section_of_flat_specialization

end HartshorneC.OddSplit
