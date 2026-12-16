module

public import HartshorneC.FullSurfaceAmbient
public import HartshorneC.DivisorUniformLabelledBound
public import HartshorneC.UniformSurface

/-! The two uniform cohomological bounds for the full arrangement. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open HartshorneC.BranchSheaf Stacks.Divisors Stacks.ProjectiveCohomology Stacks.Duality
open Stacks.AlgebraicGeometry.ProjTwistFunctor (twistFunctor)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf twistSheafOfModules)

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace LabelledSurface

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)

local instance : Mono (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal) :=
  twistedBranchInclusion_mono F.doubleUnionTwist F.leftIdeal F.leftIdeal_cartier

local instance : Mono (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal) :=
  twistedBranchInclusion_mono F.doubleUnionTwist F.rightIdeal F.rightIdeal_cartier

/-- The labelled surface admits simultaneous interpolation of the branch
pushout coefficients used to recover the two marked divisors. -/
def Interpolates : Prop :=
  ∃ (Q : ∀ n : σ.NodeLabel,
    (stalkFunctor (projectiveHypersurface q) (F.nodeStalkPoint n)).obj
      (dualizingModule (surfaceMap q)) ⟶
      ModuleCat.of ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n))
        ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n))),
    Function.Surjective (pushoutEvaluation
      F.nodeStalkPoint (F.cartierFramedNode F.doubleUnionTwist) Q)

/-- Read interpolation along any family of points equal to the labelled nodes. -/
theorem interpolates_of_nodePoints
    (x : σ.NodeLabel → projectiveHypersurface q) (hx : x = F.nodeStalkPoint)
    (h : ∃ (Q : ∀ n : σ.NodeLabel,
      (stalkFunctor (projectiveHypersurface q) (x n)).obj (dualizingModule (surfaceMap q)) ⟶
        ModuleCat.of ((projectiveHypersurface q).presheaf.stalk (x n))
          ((projectiveHypersurface q).presheaf.stalk (x n))),
      Function.Surjective (pushoutEvaluation x
        (fun n => (congrFun hx n).symm ▸ F.cartierFramedNode F.doubleUnionTwist n) Q)) :
    F.Interpolates := by
  subst x
  exact h

end LabelledSurface

section InterpolationBound

/-- The fixed labelled arrangement determines one degree bound for branch
interpolation, valid on every sufficiently large containing smooth surface
after arbitrary coefficient field extension. -/
theorem Configuration.exists_labelledSurface_interpolates
    {σ : Shape} {k : Type} [Field k] (D : Configuration σ k) :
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
  let : Fintype (σ.NodeLabel) := Fintype.ofFinite _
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
  let ψ (n : σ.NodeLabel) := (Scheme.stalkClosedPointTo (F.ambientNodeSection D η n)).hom
  have hψ := F.ambientNodeResidue_comp D η
  obtain ⟨Q, hQ⟩ := exists_surjective_pushoutEvaluation_of_negativeTwist j z
    (F.ambientNodePoint_bijective D η).injective frames ψ hψ
    F.unionIdeal F.doubleUnionBranchPullbackIso eW hres
  apply F.interpolates_of_nodePoints (fun n => j (z n)) (funext (F.ambientNodePoint_fac D η))
  exact ⟨fun n => (Q n).hom, hQ⟩

end InterpolationBound

section Vanishing

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
  {D : Configuration σ k} {q : grading k d}

theorem LabelledSurface.union_vanishing (F : LabelledSurface D q)
    (hv : Subsingleton (Ext.{0} (polynomialP3 (.of k)).unitModule
      (twistSheafOfModules (grading k)
        (immersionIdeal (F.unionIdeal.subschemeι ≫ projectiveHypersurfaceι q)) ((d : ℤ)-4)) 1)) :
    Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule F.unionTwist 1) := by
  let i := projectiveHypersurfaceι q
  let f := surfaceMap q
  have : SmoothOfRelativeDimension 2 f := F.surface.smooth
  have : Nonempty (projectiveHypersurface q) := F.surface.nonempty
  have : IsEffectiveCartierDivisor F.unionIdeal := F.unionIdeal_cartier
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  obtain ⟨e⟩ := surfaceCanonical q F.surface.nonzero
  have hh := subsingleton_ext_unit_relativeIdeal_twist k 3 (by decide)
    i F.unionIdeal.subschemeι (-(d : ℤ)) ((d : ℤ)-4)
    (immersionIdealIsoOfForm k 3 d q F.surface.nonzero) hv
  exact subsingleton_ext_unit_invertibleSheaf_of_ideal_dualizing_twist f
    (smooth_over_field_CM f) (smooth_equidimensional 2 f) (smooth_dimension 2 f)
    F.unionIdeal _ e hh

/-- Only the original ambient configuration enters the bound, even though
the equation of the surface can be chosen over any extension field. -/
theorem Configuration.eventually_union_vanishing (D : Configuration σ k) :
    ∃ b : ℕ, ∀ (K : Type) [Field K] (η : k →+* K) (d : ℕ) (_ : b ≤ d)
      (q : grading K d) (F : LabelledSurface (D.baseExtend η) q),
      Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule F.unionTwist 1) := by
  obtain ⟨b,hb⟩ := exists_subsingleton_ext_unit_idealSheaf_twist_fieldExtension k 3 D.ambientUnionIdeal
  refine ⟨(b+4).toNat, ?_⟩
  intro K _ η d hd q F
  let i := (D.ambientUnionIdeal.comap (modRed η)).subschemeι
  let j := F.unionIdeal.subschemeι ≫ projectiveHypersurfaceι q
  have he : i.ker = j.ker := by
    unfold i; rw [Scheme.IdealSheafData.ker_subschemeι]
    exact F.ambientUnionIdeal_eq D η
  let T := twistFunctor (grading K) ((d : ℤ) - 4)
  have hv := hb ((d : ℤ)-4) (by omega) K η
  apply F.union_vanishing
  exact subsingleton_ext_of_iso_target _ (T.mapIso (immersionIdealIsoOfKernelEq i j he)) 1 hv

end Vanishing

namespace LabelledSurface

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d}

/-- Both geometric inputs for recovering the two full-family divisors. -/
def Good (F : LabelledSurface D q) : Prop :=
  Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule F.unionTwist 1) ∧ F.Interpolates

end LabelledSurface

/-- A fixed arrangement has one degree bound that works over every field extension. -/
theorem Configuration.eventually_good
    {σ : Shape} {k : Type} [Field k] (D : Configuration σ k) :
    ∃ b : ℕ, ∀ {K : Type} [Field K] (η : k →+* K) {d : ℕ}, b ≤ d →
      ∀ {q : grading K d} (F : LabelledSurface (D.baseExtend η) q), F.Good := by
  obtain ⟨b, hb⟩ := D.eventually_union_vanishing
  obtain ⟨c, hc⟩ := D.exists_labelledSurface_interpolates
  refine ⟨max b c, ?_⟩
  intro K _ η d hd q F
  have : SmoothOfRelativeDimension 2 (surfaceMap q) := F.surface.smooth
  obtain ⟨e⟩ := surfaceCanonical q F.surface.nonzero
  exact ⟨hb K η d ((le_max_left _ _).trans hd) q F, hc η ((le_max_right _ _).trans hd) F e⟩

#print axioms Configuration.eventually_good

end HartshorneC.Full
