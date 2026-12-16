module

public import HartshorneC.DivisorCurveBaseChange
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ProjectiveCohomology
open Stacks.ProjectiveSpace.SerreVanishing (adjoin_one_polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf algebraicGeometry_isInvertible_twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The first cohomology vanishing of the twisted ideal of a projective
subscheme, and therefore surjectivity of restriction, survive arbitrary field
extension. The square may use any scheme model of the base-changed subscheme. -/
theorem curve_firstStage_restriction_fieldExtension
    {k K : Type u} [Field k] [Field K] (η : k →+* K) (r : ℕ) {C C' : Scheme.{u}}
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules]
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading K r)).Modules]
    {i : C ⟶ AlgebraicGeometry.Proj (polyGrading k r)} [IsClosedImmersion i]
    {i' : C' ⟶ AlgebraicGeometry.Proj (polyGrading K r)} [IsClosedImmersion i']
    {v : C' ⟶ C} (h : IsPullback v i' i (projModelMap r η)) (d : ℤ)
    (hv : Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading k r)).unitModule
      (idealTensor (immersionIdeal i) (twistingSheaf (polyGrading k r) d)) 1)) :
    Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading K r)).unitModule
      (idealTensor (immersionIdeal i') (twistingSheaf (polyGrading K r) d)) 1) ∧
      Function.Surjective (pullbackGlobalSections i' (twistingSheaf (polyGrading K r) d)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k r)
  let P' := AlgebraicGeometry.Proj (polyGrading K r)
  let L : P.Modules := twistingSheaf (polyGrading k r) d
  let L' : P'.Modules := twistingSheaf (polyGrading K r) d
  let I := immersionIdeal i
  let a := projModelMap r η
  have hη : η.Flat := by
    unfold RingHom.Flat
    let : Algebra k K := η.toAlgebra
    infer_instance
  have hspec : Flat (Spec.map (CommRingCat.ofHom η)) := Flat.SpecMap_iff.mpr hη
  have hbase := isPullback_projModelToSpec k K r η
  have : Flat a := MorphismProperty.IsStableUnderBaseChange.of_isPullback hbase hspec
  have : IsNoetherian P := Stacks.AlgebraicGeometry.Proj.isNoetherian_proj (polyGrading k r)
  let : I.IsCoherent := immersionIdeal_isCoherent i
  let : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.property L :=
    algebraicGeometry_isInvertible_twistingSheaf (polyGrading k r) (adjoin_one_polyGrading k r) d
  let : (idealTensor I L).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible P I L
  let : (idealTensor I L).IsQuasicoherent := isQuasicoherent_of_isCoherent (idealTensor I L)
  have hp := subsingleton_ext_unit_of_flat_baseChange hbase.flip (idealTensor I L) 1 hv
  let e : (Scheme.Modules.pullback a).obj (idealTensor I L) ≅ idealTensor (immersionIdeal i') L' :=
    immersionIdealTensorFlatBaseChangeIso h (projModelTwistTransport r η d)
  have hv' : Subsingleton (Ext.{u} P'.unitModule (idealTensor (immersionIdeal i') L') 1) :=
    subsingleton_ext_of_iso_target P'.unitModule e 1 hp
  let : SheafOfModules.IsInvertible P'.presheaf P'.ringCatSheaf.property L' :=
    algebraicGeometry_isInvertible_twistingSheaf (polyGrading K r) (adjoin_one_polyGrading K r) d
  exact ⟨hv', surjective_pullbackGlobalSections_of_ext_one_idealTensor i' L' hv'⟩

end HartshorneC
