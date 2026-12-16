module

public import HartshorneC.DivisorVanishingSerreDuality
public import HartshorneC.DivisorVanishingTensorDual
public import HartshorneC.DivisorVanishingFormDuality
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.Duality
open Stacks.SheafOfModules.Invertible (tensorPower)
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf)

namespace HartshorneC

universe u

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a proper Cohen–Macaulay surface, the first cohomology of the tensor inverse
of an invertible module vanishes once the first cohomology of its dualizing
twist vanishes. -/
theorem subsingleton_ext_unit_of_surface_dualizing_twist
    {k : Type u} [Field k] {S : Scheme.{u}} [HasExt.{u} S.Modules]
    (f : S ⟶ Spec (.of k)) [IsProper f] (hCM : IsCohenMacaulay S)
    (hequi : TopologicalSpace.Equidimensional S) (hdim : topologicalKrullDim S = 2)
    (N F G : S.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property N]
    [F.IsQuasicoherent]
    (hF : F ≅ tensorPower S.presheaf S.ringCatSheaf.property N (-1))
    (hG :
      let ω := relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
      idealTensor ω N ≅ G)
    (hv : Subsingleton (Ext.{u} S.unitModule G 1)) :
    Subsingleton (Ext.{u} S.unitModule F 1) := by
  let ω := relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
  have h : Subsingleton (zExt F ω 1) := subsingleton_zExt_of_inverseTensor_target N F ω G hF hG 1 hv
  let := Scheme.linearOver f
  let dual := dualizingModuleExtEquivOfIsProper f hCM hequi 2 hdim F 1
  exact subsingleton_ext_unit_of_serreDual f F 1 dual.toEquiv h

/-- Express the surface Serre-duality vanishing for the positive twist of an
effective Cartier divisor using the cohomology of its ideal tensored with a
chosen model of the dualizing module. -/
theorem subsingleton_ext_unit_invertibleSheaf_of_ideal_dualizing_twist
    {k : Type u} [Field k] {S : Scheme.{u}} [HasExt.{u} S.Modules]
    (f : S ⟶ Spec (.of k)) [IsProper f] (hCM : IsCohenMacaulay S)
    (hequi : TopologicalSpace.Equidimensional S) (hdim : topologicalKrullDim S = 2)
    (D : S.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D] (W : S.Modules)
    (eW :
      let ω := relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
      ω ≅ W)
    (hv : Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal D.subschemeι) W) 1)) :
    Subsingleton (Ext.{u} S.unitModule (Stacks.Divisors.invertibleSheaf D) 1) := by
  let F : S.Modules := Stacks.Divisors.invertibleSheaf D
  let ω := relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
  let : AlgebraicGeometry.SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property F :=
    Stacks.Divisors.isInvertible_invertibleSheaf D
  let : F.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible F
  let e : zExt F W 1 ≃+ zExt F ω 1 := zExt.congrAddEquiv (Iso.refl _) eW.symm 1
  let := Scheme.linearOver f
  let dual := dualizingModuleExtEquivOfIsProper f hCM hequi 2 hdim F 1
  exact subsingleton_ext_unit_invertibleSheaf_of_ideal_duality f W D
    (e.toEquiv.trans dual.toEquiv) hv

/-- The first cohomology of the positive Cartier twist vanishes for sufficiently
high-degree hypersurfaces in projective three-space, using adjunction in the
form of an isomorphism identifying the dualizing module. -/
theorem exists_subsingleton_ext_unit_invertibleSheaf_form_of_dualizingIso
    (k : Type u) [Field k] {Y : Scheme.{u}}
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k 3)).Modules]
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion f] :
    ∃ d₀ : ℕ, ∀ (d : ℕ) (_ : d₀ ≤ d) (q : polyGrading k 3 d)
      (_ : (q : MvPolynomial (Fin 4) k) ≠ 0),
      let S := (formZeroScheme k 3 d q).subscheme
      let i := (formZeroScheme k 3 d q).subschemeι
      let p := i ≫ projToSpecCoeff k 3
      let W := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) ((d : ℤ) - 4))
      ∀ [HasExt.{u} S.Modules] [IsProper p]
        (_ : IsCohenMacaulay S) (_ : TopologicalSpace.Equidimensional S)
        (_ : topologicalKrullDim S = 2)
        (j : Y ⟶ S) [IsClosedImmersion j] (_ : j ≫ i = f) [IsEffectiveCartierDivisor j.ker]
        (_ : relativeDualizingModule p (isQuasicoherent_homology_derivedPushforward_of_qcqs p)
          (DerivedPushforward.derivedStructureSheaf (Spec (.of k))) ≅ W),
        Subsingleton (Ext.{u} S.unitModule (invertibleSheaf j.ker) 1) := by
  obtain ⟨d₀, hd₀⟩ := exists_subsingleton_ext_unit_invertibleSheaf_form_of_duality k 3 (by decide) f
  refine ⟨d₀, ?_⟩
  intro d hd q hq S i p W hS hproper hCM hequi hdim j hj hji hD eW
  let F : S.Modules := invertibleSheaf j.ker
  let ω := relativeDualizingModule p (isQuasicoherent_homology_derivedPushforward_of_qcqs p)
    (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
  let : AlgebraicGeometry.SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property F :=
    Stacks.Divisors.isInvertible_invertibleSheaf j.ker
  let : F.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible F
  let e : zExt F W 1 ≃+ zExt F ω 1 := zExt.congrAddEquiv (Iso.refl _) eW.symm 1
  let := Scheme.linearOver p
  let dual := dualizingModuleExtEquivOfIsProper p hCM hequi 2 hdim F 1
  exact hd₀ d hd q hq j hji (e.toEquiv.trans dual.toEquiv)

end HartshorneC
