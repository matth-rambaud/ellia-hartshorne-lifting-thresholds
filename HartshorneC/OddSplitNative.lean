module

public import HartshorneC.OddSplitConormal
public import HartshorneC.OddSplitCharts

/-!
# Affine comparisons for the native conormal quotient

The conormals of the special divisor in the lifted ambient scheme and
in its special fibre give the conormal chart used by the Cartier lift.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

section SpecialConormal

variable {X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (D : X₀.IdealSheafData)

/-- The special conormal, viewed as a module on the lifted ambient scheme. -/
abbrev specialConormal : X.Modules :=
  (Scheme.Modules.pushforward r).obj (ambientConormal D.subschemeι)

local instance liftedChartAlgebra (U : X.Opens) :
    Algebra Γ(X, U) Γ(X₀, r ⁻¹ᵁ U) :=
  (r.app U).hom.toAlgebra

/-- The special conormal on a lifted affine chart is the conormal of the
special defining ideal, with scalars restricted to the lifted ring. -/
def specialConormalEquiv (U : X.affineOpens) :
    Γ(specialConormal r D, U.val) ≃ₗ[Γ(X, U.val)]
      (D.ideal (reductionOpen r U)).Cotangent := by
  have hD := congrArg (fun J : X₀.IdealSheafData => J.ideal (reductionOpen r U)) D.ker_subschemeι
  let e := (ambientConormalEquiv D.subschemeι (reductionOpen r U)).trans
    (Ideal.Cotangent.equivOfEq _ _ hD)
  refine { toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := ?_ }
  intro a z
  let z' : Γ(ambientConormal D.subschemeι, (reductionOpen r U).val) := z
  change e ((r.app U.val).hom a • z') = (r.app U.val).hom a • e z'
  exact e.map_smul _ _

theorem specialConormalEquiv_apply (U : X.affineOpens) (z : Γ(specialConormal r D, U.val)) :
    specialConormalEquiv r D U z =
      Ideal.Cotangent.equivOfEq _ _
        (congrArg (fun J : X₀.IdealSheafData => J.ideal (reductionOpen r U)) D.ker_subschemeι)
        (ambientConormalEquiv D.subschemeι (reductionOpen r U) z) := rfl

/-- The square-zero condition for the defining ideal sheaf is the same
condition on the kernel of reduction over every affine open. -/
theorem squareZero_ker_app (hsq : r.ker ^ 2 = ⊥) (U : X.affineOpens) :
    RingHom.ker (r.app U.val).hom ^ 2 = ⊥ := by
  have h := congrArg (fun I : X.IdealSheafData => I.ideal U) hsq
  change (r.ker.ideal U) ^ 2 = ⊥ at h
  rwa [r.ker_apply U] at h

variable (ρ : ambientConormal (D.subschemeι ≫ r) ⟶ specialConormal r D)

/-- A scheme-theoretic conormal quotient gives the required chart wherever
the special ideal is principal and the reduction map agrees with reduction
of conormal classes. -/
def affineConormalChartOfSpecialEquation (hsq : r.ker ^ 2 = ⊥) (U : X.affineOpens)
    (f : Γ(X₀, r ⁻¹ᵁ U.val)) (hf : D.ideal (reductionOpen r U) = Ideal.span {f})
    (hρ : ∀ z : Γ(ambientConormal (D.subschemeι ≫ r), U.val),
      reduceCotangent (D.ideal (reductionOpen r U))
        (Ideal.Cotangent.equivOfEq _ _ (ker_comp_ideal_eq_comap r D U)
          (ambientConormalEquiv (D.subschemeι ≫ r) U z)) =
        specialConormalEquiv r D U (ρ.app U.val z)) :
    AffineConormalChart r (D.subschemeι ≫ r).ker D
      (closedConormalQuotient (D.subschemeι ≫ r)) ρ U := by
  let K := (D.subschemeι ≫ r).ker
  let I := D.ideal (reductionOpen r U)
  let q := (r.app U.val).hom
  have hK : K.ideal U = (Ideal.span {f}).comap q :=
    (ker_comp_ideal_eq_comap r D U).trans (congrArg (Ideal.comap q) hf)
  refine {
    equation := f
    reductionIdeal := hf
    squareZero := squareZero_ker_app r hsq U
    ambientIdeal := hK
    ambientEquiv := (ambientConormalEquiv (D.subschemeι ≫ r) U).trans
      (Ideal.Cotangent.equivOfEq _ _ hK)
    specialEquiv := (specialConormalEquiv r D U).trans
      ((Ideal.Cotangent.equivOfEq _ _ hf).restrictScalars _)
    quotient_eq := ?_
    reduction_eq := ?_
  }
  · intro z
    rw [LinearEquiv.trans_apply, ambientConormalEquiv_quotient, Ideal.Cotangent.equivOfEq_toCotangent]
    exact congrArg _ (Subtype.ext rfl)
  · intro z
    obtain ⟨x, hx⟩ := (K.ideal U).toCotangent_surjective
      (ambientConormalEquiv (D.subschemeι ≫ r) U z)
    have h := hρ z
    rw [← hx, Ideal.Cotangent.equivOfEq_toCotangent] at h
    change I.toCotangent _ = _ at h
    rw [LinearEquiv.trans_apply, ← hx, Ideal.Cotangent.equivOfEq_toCotangent]
    change (Ideal.span {f}).toCotangent _ =
      (Ideal.Cotangent.equivOfEq _ _ hf) (specialConormalEquiv r D U (ρ.app U.val z))
    rw [← h, Ideal.Cotangent.equivOfEq_toCotangent]
    exact congrArg _ (Subtype.ext rfl)

end SpecialConormal

/-- A splitting of the native conormal map gives a relative effective
Cartier lift. The affine compatibility is needed only for reduction, as
the affine equations follow from the special Cartier hypothesis. -/
theorem exists_relativeCartier_lift_of_nativeConormal
    {S : Scheme.{u}} [Subsingleton S] (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (t : S) [IsClosedImmersion (f.fiberι t)] (D : (f.fiber t).IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (hsq : (f.fiberι t).ker ^ 2 = ⊥)
    (ρ : ambientConormal (D.subschemeι ≫ f.fiberι t) ⟶ specialConormal (f.fiberι t) D)
    (σ : specialConormal (f.fiberι t) D ⟶ ambientConormal (D.subschemeι ≫ f.fiberι t))
    (hs : σ ≫ ρ = 𝟙 _)
    (hρ : ∀ (U : X.affineOpens) (z : Γ(ambientConormal (D.subschemeι ≫ f.fiberι t), U.val)),
      let r := f.fiberι t
      letI : Algebra Γ(X, U.val) Γ(f.fiber t, r ⁻¹ᵁ U.val) := (r.app U.val).hom.toAlgebra
      reduceCotangent (D.ideal (reductionOpen r U))
        (Ideal.Cotangent.equivOfEq _ _ (ker_comp_ideal_eq_comap r D U)
          (ambientConormalEquiv (D.subschemeι ≫ r) U z)) =
        specialConormalEquiv r D U (ρ.app U.val z)) :
    ∃ D' : X.IdealSheafData,
      D'.comap (f.fiberι t) = D ∧ IsRelativeEffectiveCartierDivisor f D' := by
  let r := f.fiberι t
  have hr : Function.Surjective r := by
    intro x
    change x ∈ Set.range (f.fiberι t)
    rw [f.range_fiberι t]
    exact Subsingleton.elim (f x) t
  apply exists_relativeCartier_lift_of_splitConormal
    (D.subschemeι ≫ r).ker (closedConormalQuotient (D.subschemeι ≫ r)) ρ σ f t D hD hs
  intro x
  obtain ⟨U, g, hx, hg⟩ := exists_affineChart_special_equation r hr D hD x
  exact ⟨U, hx, ⟨affineConormalChartOfSpecialEquation r D ρ hsq U g hg (hρ U)⟩⟩

#print axioms affineConormalChartOfSpecialEquation
#print axioms exists_relativeCartier_lift_of_nativeConormal

end HartshorneC.OddSplit
