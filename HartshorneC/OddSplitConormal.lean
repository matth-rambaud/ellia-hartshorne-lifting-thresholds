module

public import HartshorneC.OddSplitCartier
public import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.AffineGenerators
public import StacksFrontier.AlgebraicGeometry.Conormal.IdealSheafDataComparison
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.PushforwardAffine

/-!
# The conormal quotient of a closed immersion

The global map in the split-conormal ideal construction is the quotient
of the pulled-back ideal under the pullback–pushforward adjunction.
Its affine comparison sends a section to its class modulo the square
of the defining ideal.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {C X : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i]

/-- The conormal module on the closed subscheme, expressed as the
pullback of its ideal sheaf. -/
abbrev closedConormal : C.Modules :=
  (Scheme.Modules.pullback i).obj (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)

/-- The conormal module pushed to the ambient scheme. -/
abbrev ambientConormal : X.Modules :=
  (Scheme.Modules.pushforward i).obj (closedConormal i)

instance isQuasicoherent_ambientConormal : (ambientConormal i).IsQuasicoherent := by
  apply Stacks.Modules.isQuasicoherent_pushforward_of_isAffineHom
  apply Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback

/-- The canonical quotient from the defining ideal to the conormal
module on the ambient scheme. -/
def closedConormalQuotient :
    (i.ker.unitSubmodule.toSheafOfModules : X.Modules) ⟶ ambientConormal i :=
  (Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf i).hom ≫
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _

/-- On an affine open the ambient conormal has sections (I/I^2). -/
def ambientConormalEquiv (U : X.affineOpens) :
    Γ(ambientConormal i, U.val) ≃ₗ[Γ(X, U.val)] (i.ker.ideal U).Cotangent := by
  let e : (ambientConormal i).val.obj (op U.val) ≅
      ModuleCat.of Γ(X, U.val) (RingHom.ker (i.app U.val).hom).Cotangent :=
    Stacks.Conormal.affineIdealPullbackIsoCotangent i U.val U.property
      (U.property.preimage i) (i.app_surjective U.val U.property)
  let e' : Γ(ambientConormal i, U.val) ≃ₗ[Γ(X, U.val)]
      (RingHom.ker (i.app U.val).hom).Cotangent :=
    CategoryTheory.Iso.toLinearEquiv (R := Γ(X, U.val)) e
  exact e'.trans (Ideal.Cotangent.equivOfEq _ _ (i.ker_apply U).symm)

/-- Under the affine comparison the quotient map sends an ideal section
to its class modulo the square of the ideal. -/
theorem ambientConormalEquiv_quotient (U : X.affineOpens) (x : i.ker.ideal U) :
    ambientConormalEquiv i U
      (Scheme.Modules.Hom.app (closedConormalQuotient i) U.val (idealSection i.ker U x)) =
        (i.ker.ideal U).toCotangent x := by
  let e := Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf i
  let y := e.hom.val.app (op U.val) (idealSection i.ker U x)
  change (Ideal.Cotangent.equivOfEq _ _ (i.ker_apply U).symm)
    ((Stacks.Conormal.affineIdealPullbackIsoCotangent i U.val U.property
      (U.property.preimage i) (i.app_surjective U.val U.property)).hom.hom
        (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _).val.app (op U.val) y)) = _
  rw [← Stacks.Conormal.pullbackSection_self i _
      U.val y, Stacks.Conormal.affineIdealPullbackIsoCotangent_hom_pullbackSection,
    Ideal.Cotangent.equivOfEq_toCotangent]
  apply congrArg (i.ker.ideal U).toCotangent
  apply Subtype.ext
  change (((Stacks.Conormal.idealSheafSectionsIso i U.val).hom.hom y :
      RingHom.ker (i.app U.val).hom) : Γ(X, U.val)) = x.val
  rw [Stacks.Conormal.idealSheafSectionsIso_hom_coe]
  have h := Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf_hom_comp_idealSheafι i
  exact congrArg (fun m => m.val.app (op U.val) (idealSection i.ker U x)) h

/-- The defining ideal of the small closed subscheme in the lifted ambient
on an affine open is the preimage of its special defining ideal. -/
theorem ker_comp_ideal_eq_comap {X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r]
    (D : X₀.IdealSheafData) (U : X.affineOpens) :
    (D.subschemeι ≫ r).ker.ideal U =
      (D.ideal (reductionOpen r U)).comap (r.app U.val).hom := by
  rw [Scheme.Hom.ker_apply, Scheme.Hom.comp_app, CommRingCat.hom_comp, ← RingHom.comap_ker]
  rw [D.ker_subschemeι_app (reductionOpen r U)]

#print axioms ambientConormalEquiv_quotient
#print axioms ker_comp_ideal_eq_comap

end HartshorneC.OddSplit
