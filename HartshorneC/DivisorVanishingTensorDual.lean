module

public import HartshorneC.DivisorVanishingIdealTwist
public import HartshorneC.DivisorVanishingSerreDuality
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.Duality.InvertibleTwistExt

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.SheafOfModules.Invertible (tensorPower)

namespace HartshorneC

universe u v

/-- Tensoring by an invertible module identifies Ext from its tensor inverse with
cohomology of the twisted target. -/
theorem subsingleton_zExt_of_inverseTensor_target
    {S : Scheme.{u}} [HasExt.{u} S.Modules] [HasDerivedCategory.{v} S.Modules]
    (N F W G : S.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property N]
    (hF : F ≅ tensorPower S.presheaf S.ringCatSheaf.property N (-1))
    (hG : idealTensor W N ≅ G)
    (j : ℕ) (hv : Subsingleton (Ext.{u} S.unitModule G j)) :
    Subsingleton (zExt F W (j : ℤ)) := by
  let Ninv : S.Modules := tensorPower S.presheaf S.ringCatSheaf.property N (-1)
  let e1 : zExt F W (j : ℤ) ≃+ zExt Ninv W j :=
    zExt.congrAddEquiv hF (Iso.refl _) j
  let e2 : zExt Ninv W j ≃+ zExt S.unitModule (idealTensor W N) j :=
    AlgebraicGeometry.zExtInverseTensorAddEquiv N W j
  let e3 : zExt S.unitModule (idealTensor W N) j ≃+ zExt S.unitModule G j :=
    zExt.congrAddEquiv (Iso.refl _) hG j
  let e4 : zExt S.unitModule G j ≃+ Ext.{u} S.unitModule G j := Ext.homAddEquiv.symm
  let e := (e1.trans e2).trans (e3.trans e4)
  exact ⟨fun x y => e.injective (hv.elim (e x) (e y))⟩

/-- Degree-one vanishing for the positive twist of an effective Cartier divisor,
given the Serre duality bijection and vanishing for the twisted ideal. -/
theorem subsingleton_ext_unit_invertibleSheaf_of_ideal_duality
    {k : Type u} [Field k] {S : Scheme.{u}} [HasExt.{u} S.Modules]
    [HasDerivedCategory.{v} S.Modules] (f : S ⟶ Spec (.of k)) (W : S.Modules)
    (D : S.IdealSheafData) [hD : Stacks.Divisors.IsEffectiveCartierDivisor D]
    (dual : zExt (C := S.Modules) (Stacks.Divisors.invertibleSheaf D) W 1 ≃
      (cohomologyOverField k f (Stacks.Divisors.invertibleSheaf D) 1 →ₗ[k] k))
    (hv : Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal D.subschemeι) W) 1)) :
    Subsingleton (Ext.{u} S.unitModule (Stacks.Divisors.invertibleSheaf D) 1) := by
  let N : S.Modules := Stacks.Divisors.negativeTwist D
  let F : S.Modules := Stacks.Divisors.invertibleSheaf D
  let : AlgebraicGeometry.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property N := hD
  let swap : idealTensor W N ≅ idealTensor N W :=
    Stacks.SheafOfModules.tensorSheafBraiding S.sheaf.obj S.ringCatSheaf.property W N
  exact subsingleton_ext_unit_of_serreDual f F 1 dual
    (subsingleton_zExt_of_inverseTensor_target N F W _ (Stacks.Divisors.invertibleSheafIsoNegativeTensorPower D)
      swap 1 hv)

end HartshorneC
