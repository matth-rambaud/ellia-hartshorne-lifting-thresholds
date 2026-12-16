module

public import HartshorneC.DivisorUniformField
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.IdealMultipleKernel
public import StacksFrontier.AlgebraicGeometry.Duality.IdealPowerSubmoduleArtinRees

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open Stacks.Algebraization (idealPowerMultiple)

namespace HartshorneC

universe u

/-- The kernel of restriction of the ideal of `Y` to the closed subscheme
`Z` is the product of their ideal sheaves. -/
def restrictionKernelIdealIsoProduct {X : Scheme.{u}} (I J : X.IdealSheafData) :
    kernel ((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app
      (immersionIdeal I.subschemeι)) ≅ immersionIdeal (J * I).subschemeι := by
  let F : X.Modules := I.unitSubmodule.toSheafOfModules
  let H : X.Modules := X.unitModule
  let f := (Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app F
  let : F.IsQuasicoherent := I.unitSubmodule_isQuasicoherent
  let e : immersionIdeal I.subschemeι ≅ F := (Stacks.ClosedSubscheme.unitSubmoduleIsoKernel I).symm
  let adj := Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι
  let kerChange : kernel (adj.unit.app (immersionIdeal I.subschemeι)) ≅ kernel f :=
    kernel.mapIso _ _ e ((Scheme.Modules.pullback J.subschemeι ⋙
      Scheme.Modules.pushforward J.subschemeι).mapIso e) (adj.unit.naturality e.hom).symm
  have he : Stacks.Algebraization.kernelSubmodule f = idealPowerMultiple J 1 F := by
    change Stacks.Algebraization.kernelSubmodule (adj.unit.app F) = idealPowerMultiple J 1 F
    simpa only [Scheme.IdealSheafData.ker_subschemeι] using
      Stacks.Algebraization.kernelSubmodule_unit_app_eq_idealMultiple F J.subschemeι
  have hprod : idealPowerSub J 1 I.unitSubmodule = (J * I).unitSubmodule := by
    have h (U : X.affineOpens) :
        secs (idealPowerSub J 1 I.unitSubmodule) U.val = secs (J * I).unitSubmodule U.val := by
      have hsecs (D : X.IdealSheafData) : secs D.unitSubmodule U.val =
          (D.ideal U : Submodule Γ(X, U.val) Γ(X, U.val)) := D.unitSubmodule_obj_affine U
      rw [idealPowerSub_obj_affine J 1 I.unitSubmodule I.unitSubmodule_isQuasicoherent U, pow_one]
      rw [hsecs I, hsecs (J * I)]
      exact Ideal.smul_eq_mul (J.ideal U) (I.ideal U)
    exact le_antisymm (Stacks.Algebraization.submodule_le_of_affine _ _ fun U => (h U).le)
      (Stacks.Algebraization.submodule_le_of_affine _ _ fun U => (h U).ge)
  let t : (idealPowerMultiple J 1 F).toSheafOfModules ⟶ H :=
    subι (idealPowerMultiple J 1 F) ≫ subι I.unitSubmodule
  let : Mono t := mono_subι_comp _ (mono_subι I.unitSubmodule) _
  exact kerChange ≪≫ (Stacks.Algebraization.kernelSubmoduleIso f).symm ≪≫
    eqToIso (congrArg (fun Q : F.Submodule => (Q.toSheafOfModules : X.Modules)) he) ≪≫
    imageSubmoduleIso t ‹Mono t› ≪≫
    eqToIso (congrArg (fun Q : H.Submodule => (Q.toSheafOfModules : X.Modules)) hprod) ≪≫
    Stacks.ClosedSubscheme.unitSubmoduleIsoKernel (J * I)

end HartshorneC
