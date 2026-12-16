module

public import HartshorneC.DivisorVanishingIdeal

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

universe u

private theorem mono_unitToPushforwardUnit_id (X : Scheme.{u}) :
    Mono (Scheme.Modules.unitToPushforwardUnit (𝟙 X)) := by
  have h : Scheme.Modules.unitToPushforwardUnit (𝟙 X) ≫
      (Scheme.Modules.pushforwardId X).hom.app X.unitModule = 𝟙 X.unitModule := by
    ext U x
    rfl
  exact mono_of_mono_fac h

theorem mono_unitToPushforwardUnit_of_isIso {Z Y : Scheme.{u}} (e : Z ≅ Y) :
    Mono (Scheme.Modules.unitToPushforwardUnit e.hom) := by
  have h := Scheme.Modules.unitToPushforwardUnit_comp e.inv e.hom
  have : Mono (Scheme.Modules.unitToPushforwardUnit (e.inv ≫ e.hom)) := by
    rw [e.inv_hom_id]
    exact mono_unitToPushforwardUnit_id Y
  exact mono_of_mono_fac h

/-- An isomorphism of source schemes over the target preserves the ideal module
of an immersion. -/
def immersionIdealIsoOfSourceIso {Z Y X : Scheme.{u}} (e : Z ≅ Y) (i : Y ⟶ X) :
    immersionIdeal (e.hom ≫ i) ≅ immersionIdeal i := by
  let F := Scheme.Modules.pushforward i
  let : F.IsRightAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction i).isRightAdjoint
  let q := Scheme.Modules.unitToPushforwardUnit i
  let b := F.map (Scheme.Modules.unitToPushforwardUnit e.hom) ≫
    (Scheme.Modules.pushforwardComp e.hom i).hom.app Z.unitModule
  have : Mono (Scheme.Modules.unitToPushforwardUnit e.hom) := mono_unitToPushforwardUnit_of_isIso e
  have : Mono b := inferInstanceAs (Mono (F.map (Scheme.Modules.unitToPushforwardUnit e.hom) ≫ _))
  have hb : q ≫ b = Scheme.Modules.unitToPushforwardUnit (e.hom ≫ i) :=
    Scheme.Modules.unitToPushforwardUnit_comp e.hom i
  exact (kernelIsoOfEq hb).symm ≪≫ kernelCompMono q b

/-- Closed immersions defining the same closed subscheme have isomorphic ideals
as modules on their common ambient scheme. -/
def immersionIdealIsoOfKernelEq {Z Y X : Scheme.{u}}
    (i : Z ⟶ X) (j : Y ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : i.ker = j.ker) : immersionIdeal i ≅ immersionIdeal j := by
  let e := IsClosedImmersion.lift j i (le_of_eq h.symm)
  have he : e ≫ j = i := IsClosedImmersion.lift_fac _ _ _
  have : IsIso e := IsClosedImmersion.isIso_of_ker_eq i j e he h
  exact eqToIso (congrArg immersionIdeal he.symm) ≪≫ immersionIdealIsoOfSourceIso (asIso e) j

end HartshorneC
