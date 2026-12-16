module

public import HartshorneC.DivisorVanishingTensorDual
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorInvertibleSheaf

/-! Vanishing for maps from the divisor ideal in terms of the positive twist. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.Divisors

namespace HartshorneC.OddSplit

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem ideal_ext_one_of_twist {X : Scheme.{u}} [HasExt.{u} X.Modules]
    [HasDerivedCategory.{v} X.Modules] (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D] {L : X.Modules} (e : invertibleSheaf' D ≅ L)
    (K : X.Modules)
    (hv : Subsingleton (Ext.{u} X.unitModule (idealTensor K L) 1)) :
    Subsingleton (Ext.{u} (C := X.Modules) (negativeTwist' D) K 1) := by
  let A : X.Modules := invertibleSheaf' D
  let B : X.Modules := negativeTwist' D
  let : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property A :=
    invertibleSheaf_isInvertible D
  let t : idealTensor K A ≅ idealTensor K L :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj K).mapIso e
  have hz : Subsingleton (zExt (C := X.Modules) B K (↑(1 : ℕ) : ℤ)) :=
    subsingleton_zExt_of_inverseTensor_target A B K _ (negativeTwistIso D).symm t 1 hv
  let a : Ext.{u} (C := X.Modules) B K 1 ≃+ zExt (C := X.Modules) B K (↑(1 : ℕ) : ℤ) :=
    Ext.homAddEquiv
  exact ⟨fun x y => a.injective (hz.elim _ _)⟩

#print axioms ideal_ext_one_of_twist

end HartshorneC.OddSplit
