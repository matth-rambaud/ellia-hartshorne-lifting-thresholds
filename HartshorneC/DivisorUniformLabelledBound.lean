module

public import HartshorneC.DivisorUniformLabelled
public import HartshorneC.DivisorUniformPushoutEvaluation
public import HartshorneC.IncidenceCartierAmbientEvaluation

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open HartshorneC.Configuration HartshorneC.BranchSheaf Stacks.Duality
open Stacks.Divisors (IsEffectiveCartierDivisor)
open Stacks.ProjectiveCohomology (polyGrading)

namespace HartshorneC

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The fixed labelled arrangement determines one degree bound for branch
interpolation, valid on every sufficiently large containing smooth surface
after arbitrary coefficient field extension. -/
theorem Configuration.exists_labelledSurface_interpolates
    {p : ℕ} [NeZero p] {k : Type} [Field k] {ι : ZMod p →+* k} (D : Configuration ι) :
    ∃ b : ℕ, ∀ {K : Type} [Field K] (η : k →+* K) {d : ℕ}, b ≤ d →
      ∀ {q : grading K d} (F : LabelledSurface (D.baseExtend η) q),
        (dualizingModule (surfaceMap q) ≅ embeddedTwist (projectiveHypersurfaceι q) ((d : ℤ) - 4)) →
        F.Interpolates := by
  let hExt (X : Scheme) : HasExt.{0} X.Modules := hasExt_of_hasDerivedCategory X.Modules
  let : HasExt.{0} (polynomialP3 (.of k)).Modules := hExt _
  obtain ⟨b, hb⟩ := exists_surjective_pullbackGlobalSections_relativeIdeal_twist_fieldExtension k 3
    D.ambientUnionIdeal D.ambientNodeIdeal
  refine ⟨b.toNat + 4, ?_⟩
  intro K hK η d hd q F eW
  let S := projectiveHypersurface q
  let i := projectiveHypersurfaceι q
  let e := (d : ℤ) - 4
  let L := embeddedTwist i e
  let Z := LabelledSurface.ambientNodeScheme D η
  let j := F.ambientNodeEmbedding D η
  let z := F.ambientNodePoint D η
  let : Fintype (NodeLabel (η.comp ι)) := Fintype.ofFinite _
  let : IsAffine Z := F.ambientNodeScheme_isAffine D η
  let : Finite Z := Finite.of_surjective z (F.ambientNodePoint_bijective D η).surjective
  let : HasExt.{0} (polynomialP3 (.of K)).Modules := hExt _
  let : IsNoetherian (polynomialP3 (.of K)) :=
    Stacks.AlgebraicGeometry.Proj.isNoetherian_proj (polyGrading K 3)
  let : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian i
  let : IsEffectiveCartierDivisor F.unionIdeal := F.unionIdeal_cartier
  let : Mono (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal) :=
    twistedBranchInclusion_mono F.doubleUnionTwist F.leftIdeal F.leftIdeal_cartier
  let : Mono (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal) :=
    twistedBranchInclusion_mono F.doubleUnionTwist F.rightIdeal F.rightIdeal_cartier
  let : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property L := embeddedTwist_isInvertible i e
  have he : b ≤ e := by dsimp [e]; omega
  have hres : Function.Surjective (pullbackGlobalSections j
      (idealTensor (immersionIdeal F.unionIdeal.subschemeι) L)) :=
    hb e he K η i F.unionIdeal.subschemeι (F.ambientUnionIdeal_eq D η).symm j
      (F.ambientNodeEmbedding_fac D η)
  let frames := F.ambientCartierFramedNode D η
  let ψ (n : NodeLabel (η.comp ι)) := (Scheme.stalkClosedPointTo (F.ambientNodeSection D η n)).hom
  have hψ := F.ambientNodeResidue_comp D η
  obtain ⟨Q, hQ⟩ := exists_surjective_pushoutEvaluation_of_negativeTwist j z
    (F.ambientNodePoint_bijective D η).injective frames ψ hψ
    F.unionIdeal F.doubleUnionBranchPullbackIso eW hres
  apply F.interpolates_of_nodePoints (fun n => j (z n)) (funext (F.ambientNodePoint_fac D η))
  exact ⟨fun n => (Q n).hom, hQ⟩

end HartshorneC
