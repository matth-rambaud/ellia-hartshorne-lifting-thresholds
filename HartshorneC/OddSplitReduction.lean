module

public import HartshorneC.OddSplitConormalMap
public import HartshorneC.OddSplitNative

/-!
# Cartier lifting from a section of conormal reduction

The native morphism from the conormal in the lifted ambient scheme to
the conormal in the special fibre has the required affine formula.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section Reduction

variable {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (D : X₀.IdealSheafData)

local instance reductionChartAlgebra (U : X.Opens) :
    Algebra Γ(X, U) Γ(X₀, r ⁻¹ᵁ U) := (r.app U).hom.toAlgebra

/-- The native conormal reduction, written over the lifted ambient scheme. -/
def conormalReduction : ambientConormal (D.subschemeι ≫ r) ⟶ specialConormal r D :=
  ambientConormalSquareMap D.subschemeι (D.subschemeι ≫ r)
    (𝟙 _) r (Category.id_comp _).symm

/-- Each affine local section of the native conormal reduction is the
class of the reduced equation. -/
theorem conormalReduction_app (U : X.affineOpens)
    (z : Γ(ambientConormal (D.subschemeι ≫ r), U.val)) :
    reduceCotangent (D.ideal (reductionOpen r U))
      (Ideal.Cotangent.equivOfEq _ _ (ker_comp_ideal_eq_comap r D U)
        (ambientConormalEquiv (D.subschemeι ≫ r) U z)) =
      specialConormalEquiv r D U ((conormalReduction r D).app U.val z) := by
  let j := D.subschemeι ≫ r
  let a : (j.ker.unitSubmodule.toSheafOfModules : X.Modules) ⟶ ambientConormal j :=
    closedConormalQuotient j
  let e := ambientConormalEquiv j U
  let V := reductionOpen r U
  obtain ⟨x, hx⟩ := (j.ker.ideal U).toCotangent_surjective (e z)
  have hz : z = Scheme.Modules.Hom.app a U.val (idealSection j.ker U x) :=
    e.injective (hx.symm.trans (ambientConormalEquiv_quotient j U x).symm)
  have hD := congrArg (fun J : X₀.IdealSheafData => J.ideal V) D.ker_subschemeι
  have hy : (r.app U.val).hom (x : Γ(X, U.val)) ∈ D.subschemeι.ker.ideal V := by
    rw [hD]
    exact (congrArg (fun I : Ideal Γ(X, U.val) => x.val ∈ I)
      (ker_comp_ideal_eq_comap r D U)).mp x.property
  let y : D.subschemeι.ker.ideal V := ⟨(r.app U.val).hom x, hy⟩
  rw [← hx, Ideal.Cotangent.equivOfEq_toCotangent, specialConormalEquiv_apply, hz]
  have happ := ambientConormalSquareMap_toCotangent D.subschemeι j (𝟙 _) r
    (Category.id_comp _).symm U V.property x y rfl
  change _ = (Ideal.Cotangent.equivOfEq _ _ hD)
    (ambientConormalEquiv D.subschemeι V
      ((ambientConormalSquareMap D.subschemeι j (𝟙 _) r (Category.id_comp _).symm).app U.val
        (Scheme.Modules.Hom.app a U.val (idealSection j.ker U x))))
  rw [happ, Ideal.Cotangent.equivOfEq_toCotangent]
  rfl

end Reduction

/-- A section of scheme-theoretic conormal reduction lifts a special
effective Cartier divisor to a relative effective Cartier divisor. -/
theorem exists_relativeCartier_lift_of_section {S X : Scheme.{u}} [Subsingleton S]
    (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (t : S) [IsClosedImmersion (f.fiberι t)] (D : (f.fiber t).IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (hsq : (f.fiberι t).ker ^ 2 = ⊥)
    (σ : specialConormal (f.fiberι t) D ⟶ ambientConormal (D.subschemeι ≫ f.fiberι t))
    (hs : σ ≫ conormalReduction (f.fiberι t) D = 𝟙 _) :
    ∃ D' : X.IdealSheafData,
      D'.comap (f.fiberι t) = D ∧ IsRelativeEffectiveCartierDivisor f D' :=
  exists_relativeCartier_lift_of_nativeConormal f t D hD hsq _ σ hs
    (conormalReduction_app (f.fiberι t) D)

#print axioms conormalReduction_app
#print axioms exists_relativeCartier_lift_of_section

end HartshorneC.OddSplit
