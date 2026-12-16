module

public import HartshorneC.DivisorCurveFieldExtension
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumPullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ProjectiveCohomology (polyGrading projModelMap)
open Stacks.AlgebraicGeometry.ProjTwistFunctor (twistFunctor)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules)

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- One high-twist threshold for an ambient ideal works over every field
extension and for every Cartesian model of the extended subscheme. -/
theorem exists_subsingleton_ext_unit_immersionIdeal_twist_fieldExtension
    (k : Type u) [Field k] (r : ℕ) {Y : Scheme.{u}}
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k r)) [IsClosedImmersion i] :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e →
      ∀ (K : Type u) [Field K] (η : k →+* K) {Y' : Scheme.{u}}
        [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading K r)).Modules]
        (i' : Y' ⟶ AlgebraicGeometry.Proj (polyGrading K r)) [IsClosedImmersion i']
        (v : Y' ⟶ Y) (_ : IsPullback v i' i (projModelMap r η)),
        Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading K r)).unitModule
          (twistSheafOfModules (polyGrading K r) (immersionIdeal i') e) 1) := by
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_immersionIdeal_twist k r i
  refine ⟨b, ?_⟩
  intro e he K hK η Y' hExt i' hi' v cart
  exact (curve_firstStage_restriction_fieldExtension η r cart e (hb e he)).1

/-- The same uniform vanishing expressed directly on the closed subscheme
specified by an extended ideal sheaf. -/
theorem exists_subsingleton_ext_unit_idealSheaf_twist_fieldExtension
    (k : Type u) [Field k] (r : ℕ)
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules]
    (I : (AlgebraicGeometry.Proj (polyGrading k r)).IdealSheafData) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e →
      ∀ (K : Type u) [Field K] (η : k →+* K)
        [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading K r)).Modules],
        Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading K r)).unitModule
          (twistSheafOfModules (polyGrading K r)
            (immersionIdeal (I.comap (projModelMap r η)).subschemeι) e) 1) := by
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_immersionIdeal_twist_fieldExtension k r I.subschemeι
  refine ⟨b, ?_⟩
  intro e he K hK η hExt
  let P' := AlgebraicGeometry.Proj (polyGrading K r)
  let a := projModelMap r η
  have hη : η.Flat := by
    unfold RingHom.Flat
    let : Algebra k K := η.toAlgebra
    infer_instance
  have hspec : Flat (Spec.map (CommRingCat.ofHom η)) := Flat.SpecMap_iff.mpr hη
  have hbase := Stacks.ProjectiveCohomology.isPullback_projModelToSpec k K r η
  have : Flat a := MorphismProperty.IsStableUnderBaseChange.of_isPullback hbase hspec
  let j := pullback.snd I.subschemeι a
  let v := pullback.fst I.subschemeι a
  have hj : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.snd I.subschemeι a))
  have hv := hb e he K η j v (IsPullback.of_hasPullback I.subschemeι a)
  have hk : j.ker = (I.comap a).subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    change (pullback.snd I.subschemeι a).ker = I.comap a
    rw [ker_pullback_snd_eq_comap_of_flat I.subschemeι a, Scheme.IdealSheafData.ker_subschemeι]
  let T : P'.Modules ⥤ P'.Modules := twistFunctor (polyGrading K r) e
  let iso := T.mapIso (immersionIdealIsoOfKernelEq j (I.comap a).subschemeι hk)
  exact subsingleton_ext_of_iso_target P'.unitModule iso 1 hv

/-- A fixed ideal and its product with a second fixed ideal have a common
first-cohomology bound after every coefficient field extension. -/
theorem exists_subsingleton_ext_unit_idealSheaf_and_product_twist_fieldExtension
    (k : Type u) [Field k] (r : ℕ)
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules]
    (I J : (AlgebraicGeometry.Proj (polyGrading k r)).IdealSheafData) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e →
      ∀ (K : Type u) [Field K] (η : k →+* K)
        [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading K r)).Modules],
        let a := projModelMap r η
        let P' := AlgebraicGeometry.Proj (polyGrading K r)
        Subsingleton (Ext.{u} P'.unitModule
          (twistSheafOfModules (polyGrading K r) (immersionIdeal (I.comap a).subschemeι) e) 1) ∧
        Subsingleton (Ext.{u} P'.unitModule
          (twistSheafOfModules (polyGrading K r)
            (immersionIdeal (J.comap a * I.comap a).subschemeι) e) 1) := by
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_idealSheaf_twist_fieldExtension k r I
  obtain ⟨c, hc⟩ := exists_subsingleton_ext_unit_idealSheaf_twist_fieldExtension k r (J * I)
  refine ⟨max b c, ?_⟩
  intro e he K hK η hExt
  refine ⟨hb e ((le_max_left b c).trans he) K η, ?_⟩
  rw [← AlgebraicGeometry.comap_mul]
  exact hc e ((le_max_right b c).trans he) K η

/-- In projective three-space the simultaneous vanishing at degree `d - 4`
holds above a single bound on the natural hypersurface degree `d`. -/
theorem exists_subsingleton_ext_unit_idealSheaf_and_product_degree_sub_four_fieldExtension
    (k : Type u) [Field k]
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k 3)).Modules]
    (I J : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData) :
    ∃ b : ℕ, ∀ d : ℕ, b ≤ d →
      ∀ (K : Type u) [Field K] (η : k →+* K)
        [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading K 3)).Modules],
        let a := projModelMap 3 η
        let P' := AlgebraicGeometry.Proj (polyGrading K 3)
        Subsingleton (Ext.{u} P'.unitModule
          (twistSheafOfModules (polyGrading K 3) (immersionIdeal (I.comap a).subschemeι) ((d : ℤ) - 4)) 1) ∧
        Subsingleton (Ext.{u} P'.unitModule
          (twistSheafOfModules (polyGrading K 3)
            (immersionIdeal (J.comap a * I.comap a).subschemeι) ((d : ℤ) - 4)) 1) := by
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_idealSheaf_and_product_twist_fieldExtension k 3 I J
  refine ⟨b.toNat + 4, ?_⟩
  intro d hd K hK η hExt
  exact hb ((d : ℤ) - 4) (by omega) K η

end HartshorneC
