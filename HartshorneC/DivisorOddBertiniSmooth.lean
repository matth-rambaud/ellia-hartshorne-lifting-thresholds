module

public import HartshorneC.DivisorOddBertiniJets
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniJacobianDivisor

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Bertini Stacks.ImmersionEvaluationSurjective Stacks.LinearSubspace

namespace HartshorneC

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- In a flat parameter open whose universal divisors avoid the forbidden set,
surjective first-jet evaluation on the complement gives a smooth parameter
open. -/
theorem exists_smooth_parameterOpen_of_surj_evalVector_away
    (D : FamilyDivisors.{u, u}) [IsAlgClosed D.k] [Smooth D.toBase]
    [NoetherianSpace D.universalDivisorScheme]
    (W : D.parameterBase.Opens) (hW : (W : Set D.parameterBase).Nonempty)
    (hflat : Flat (D.universalFamilyMapOver W))
    {n : ℕ} (hnr : n + 1 ≤ Nat.card D.basisIndex)
    (hX : topologicalKrullDim D.X ≤ (n : WithBot ℕ∞)) (Z : Set D.X)
    (havoid : ∀ x : D.X, IsClosed ({x} : Set D.X) → x ∈ Z →
      ∀ w : (D.universalDivisorSchemeOver W).toScheme,
        IsClosed ({w} : Set (D.universalDivisorSchemeOver W).toScheme) →
        D.parameterProjection.base (D.universalDivisor.subschemeι.base
          ((D.universalDivisorSchemeOver W).ι.base w)) ≠ x)
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → x ∉ Z →
      topologicalKrullDimAt D.X x = (n : WithBot ℕ∞) ∧ Function.Surjective (D.evalVector x)) :
    ∃ U : D.parameterBase.Opens, (U : Set D.parameterBase).Nonempty ∧
      ((D.universalFamilyMap ⁻¹ᵁ U : D.universalDivisorScheme.Opens) :
        Set D.universalDivisorScheme) ⊆
        (D.universalFamilyMap.smoothLocus : Set D.universalDivisorScheme) := by
  have hr : 0 < Module.finrank D.k D.V := by
    rw [D.natCard_basisIndex] at hnr
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let b := D.basis.reindex (finCongr hm)
  have hb (i : Fin (m + 1)) : b i = D.basis (D.basisIndexEquiv b i).down :=
    D.basisIndexEquiv_reindex_basis hm i
  refine exists_smooth_parameterOpen_of_evalMatrix_away D W hW hnr hX Z havoid
    fun x hx hxZ => ?_
  obtain ⟨hdim, hev⟩ := hjet x hx hxZ
  obtain ⟨M, hM, hker⟩ := exists_evalMatrix_of_surjective_evalVector D hx hdim hev
  refine ⟨M, hM, fun w hw hwx hform => ?_⟩
  apply D.mem_smoothLocus_of_mem_smoothLocus_residueCoordDivisor W hflat w
  apply D.jacobianAtDivisor b hb W hflat x hx M _ w hw hwx hform
  intro c
  rw [hker, D.evalCoord_sectionOf_apply]
  have hsum : (∑ i, c (D.basisIndexEquiv b i) • b i) =
      ∑ i, c (ULift.up i) • D.basis i := by
    simp only [hb]
    exact (Equiv.sum_comp (D.basisIndexEquiv b)
      (fun i : D.basisIndex => c i • D.basis i.down)).trans
      ((Equiv.sum_comp (Equiv.ulift.symm : Fin (Module.finrank D.k D.V) ≃ D.basisIndex)
        (fun i : D.basisIndex => c i • D.basis i.down)).symm)
  rw [hsum]

/-- The nonvanishing parameter open at a rational point excludes every
universal-divisor point over that point. -/
theorem avoids_rational_point_over_rationalPointOpen
    (D : FamilyDivisors.{u, u}) {U : D.X.Opens}
    (e : D.restrictedModule U ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (x₀ : Spec (.of D.k) ⟶ U.toScheme)
    (hx : (x₀ ≫ U.ι) ≫ D.toBase = 𝟙 (Spec (.of D.k)))
    {x : D.X} (hr : Set.range (x₀ ≫ U.ι) = {x})
    (w : D.universalDivisorScheme)
    (hw : D.universalFamilyMap w ∈ FamilyDivisors.rationalPointOpen e x₀) :
    D.parameterProjection (D.universalDivisor.subschemeι w) ≠ x := by
  intro h
  let z := D.universalDivisor.subschemeι w
  have hp := AffineSpace.isPullback_map (n := D.basisIndex) (x₀ ≫ U.ι)
  let a := hp.flip.isoPullback
  have ha : a.hom ≫ pullback.snd (x₀ ≫ U.ι) D.parameterProjection =
      D.rationalPointSection (x₀ ≫ U.ι) := hp.flip.isoPullback_hom_snd
  have hz : z ∈ Set.range (pullback.snd (x₀ ≫ U.ι) D.parameterProjection) := by
    rw [Scheme.Pullback.range_snd, hr]
    exact h
  obtain ⟨q, hq⟩ := hz
  let v := a.inv q
  have hv : D.rationalPointSection (x₀ ≫ U.ι) v = z := by
    rw [← ha, Scheme.Hom.comp_apply]
    have he : a.hom v = q := by simp [v, ← Scheme.Hom.comp_apply]
    rw [he, hq]
  have hv' : D.universalFamilyMap w = v := by
    change D.parameterBaseMap z = v
    rw [← hv]
    exact D.parameterBaseMap_rationalPointSection (x₀ ≫ U.ι) hx v
  rw [hv'] at hw
  have hnot := (FamilyDivisors.mem_rationalPointOpen_iff e x₀ v).mp hw
  rw [hv] at hnot
  have hzRange : z ∈ Set.range (D.universalDivisor.subschemeι.base) := ⟨w, rfl⟩
  have hzSupport := D.universalDivisor.range_subschemeι ▸ hzRange
  exact hnot ((D.universalDivisor.mem_supportSet_iff_mem_support).mpr hzSupport)

/-- The nonvanishing conditions at finitely many rational points and generic
flatness hold simultaneously on a nonempty parameter open. -/
theorem exists_flat_parameterOpen_avoiding_finite
    (D : FamilyDivisors.{u, u}) [Smooth D.toBase] [QuasiCompact D.toBase]
    (Z : Set D.X) (hZ : Z.Finite)
    (hpoint : ∀ x : Z, ∃ (U : D.X.Opens)
      (e : D.restrictedModule U ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
      (x₀ : Spec (.of D.k) ⟶ U.toScheme),
        (x₀ ≫ U.ι) ≫ D.toBase = 𝟙 (Spec (.of D.k)) ∧
        Set.range (x₀ ≫ U.ι) = {x.val} ∧
        ∃ i, FamilyDivisors.rationalPointCoeff e x₀ i ≠ 0) :
    ∃ W : D.parameterBase.Opens, (W : Set D.parameterBase).Nonempty ∧
      Flat (D.universalFamilyMapOver W) ∧
      ∀ w : D.universalDivisorScheme, D.universalFamilyMap w ∈ W →
        D.parameterProjection (D.universalDivisor.subschemeι w) ∉ Z := by
  classical
  let : Fintype Z := hZ.fintype
  choose U e x₀ hx hr hcoeff using hpoint
  let V (x : Z) := FamilyDivisors.rationalPointOpen (e x) (x₀ x)
  obtain ⟨W₀, hW₀, hflat⟩ := D.exists_nonempty_opens_flat_universalFamilyMapOver
  let S := insert W₀ (Finset.univ.image V)
  let W := S.inf id
  have hW : (W : Set D.parameterBase).Nonempty :=
    D.nonempty_finsetInf_parameterBase S (fun A hA => by
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact hW₀
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨i, hi⟩ := hcoeff x
        exact FamilyDivisors.nonempty_rationalPointOpen (e x) (x₀ x) hi)
  have hle : W ≤ W₀ := Finset.inf_le (f := id) (Finset.mem_insert_self _ _)
  have hleV (x : Z) : W ≤ V x :=
    Finset.inf_le (f := id) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem V (Finset.mem_univ x)))
  have hflatW : Flat (D.universalFamilyMapOver W) := by
    let j := D.universalDivisorScheme.homOfLE
      (show D.universalDivisorSchemeOver W ≤ D.universalDivisorSchemeOver W₀ from
        fun z hz => hle hz)
    have hcomp : j ≫ D.universalFamilyMapOver W₀ = D.universalFamilyMapOver W := by
      simp [j, FamilyDivisors.universalFamilyMapOver]
    rw [← hcomp]
    infer_instance
  refine ⟨W, hW, hflatW, fun w hw hz => ?_⟩
  let x : Z := ⟨D.parameterProjection (D.universalDivisor.subschemeι w), hz⟩
  exact (avoids_rational_point_over_rationalPointOpen D (e x) (x₀ x) (hx x) (hr x) w
    (hleV x hw)) rfl

/-- A closed point over an algebraically closed field can be read in a
trivializing chart as a rational point with a nonzero evaluation coefficient
when the system generates at that point. -/
theorem exists_rationalPoint_chart_of_generates
    (D : FamilyDivisors.{u, u}) [IsAlgClosed D.k] [LocallyOfFiniteType D.toBase]
    (hgen : D.Generates) (x : D.X) (hx : IsClosed ({x} : Set D.X)) :
    ∃ (U : D.X.Opens)
      (e : D.restrictedModule U ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
      (x₀ : Spec (.of D.k) ⟶ U.toScheme),
        (x₀ ≫ U.ι) ≫ D.toBase = 𝟙 (Spec (.of D.k)) ∧
        Set.range (x₀ ≫ U.ι) = {x} ∧
        ∃ i, FamilyDivisors.rationalPointCoeff e x₀ i ≠ 0 := by
  obtain ⟨C, -, hxC⟩ := D.exists_chart_le ⊤ x trivial
  let y : C.U.toScheme := ⟨x, hxC⟩
  have hy : IsClosed ({y} : Set C.U.toScheme) := by
    have hpre : ({y} : Set C.U.toScheme) = C.U.ι ⁻¹' ({x} : Set D.X) := by
      ext z
      exact ⟨fun hz => by subst z; rfl, fun hz => Subtype.ext hz⟩
    rw [hpre]
    exact hx.preimage C.U.ι.continuous
  let g := C.U.ι ≫ D.toBase
  let : Algebra D.k (C.U.toScheme.residueField y) :=
    ((Scheme.ΓSpecIso (.of D.k)).inv ≫ g.appTop ≫ C.U.toScheme.Γevaluation y).hom.toAlgebra
  have hg : IsIso (C.U.toScheme.fromSpecResidueField y ≫ g) := by
    rw [fromSpecResidueField_comp_eq_Spec_map_algebraMap D.k g y]
    have : IsIso (CommRingCat.ofHom (algebraMap D.k (C.U.toScheme.residueField y))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (bijective_algebraMap_residueField_of_isClosed g y hy)
    infer_instance
  let x₀ := inv (C.U.toScheme.fromSpecResidueField y ≫ g) ≫ C.U.toScheme.fromSpecResidueField y
  have hbase : (x₀ ≫ C.U.ι) ≫ D.toBase = 𝟙 (Spec (.of D.k)) := by
    simp [x₀, g, Category.assoc]
  have hr : Set.range (x₀ ≫ C.U.ι) = {x} := by
    have hs : Function.Surjective ⇑(inv (C.U.toScheme.fromSpecResidueField y ≫ g)) :=
      (Scheme.homeoOfIso (asIso (inv (C.U.toScheme.fromSpecResidueField y ≫ g)))).surjective
    change Set.range (C.U.ι.base ∘ (C.U.toScheme.fromSpecResidueField y).base ∘
      (inv (C.U.toScheme.fromSpecResidueField y ≫ g)).base) = _
    rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ,
      Scheme.range_fromSpecResidueField, Set.image_singleton]
    rfl
  have : IsAffine C.U.toScheme := C.isAffine
  exact ⟨C.U, C.triv, x₀, hbase, hr,
    FamilyDivisors.exists_rationalPointCoeff_ne_zero_of_generates hgen C.triv x₀
      (Classical.arbitrary (Spec (.of D.k)))⟩

/-- A generating linear system that separates first jets away from a finite
set of closed points has a common smoothness and avoidance parameter open. -/
theorem exists_smooth_parameterOpen_avoiding_finite
    (D : FamilyDivisors.{u, u}) [IsAlgClosed D.k] [Smooth D.toBase]
    [QuasiCompact D.toBase] [NoetherianSpace D.universalDivisorScheme]
    (hgen : D.Generates)
    {n : ℕ} (hnr : n + 1 ≤ Nat.card D.basisIndex)
    (hX : topologicalKrullDim D.X ≤ (n : WithBot ℕ∞)) (Z : Set D.X)
    (hZ : Z.Finite) (hZc : ∀ x ∈ Z, IsClosed ({x} : Set D.X))
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → x ∉ Z →
      topologicalKrullDimAt D.X x = (n : WithBot ℕ∞) ∧ Function.Surjective (D.evalVector x)) :
    ∃ U : D.parameterBase.Opens, (U : Set D.parameterBase).Nonempty ∧
      ((D.universalFamilyMap ⁻¹ᵁ U : D.universalDivisorScheme.Opens) :
        Set D.universalDivisorScheme) ⊆
        (D.universalFamilyMap.smoothLocus : Set D.universalDivisorScheme) ∧
      ∀ w : D.universalDivisorScheme, D.universalFamilyMap w ∈ U →
        D.parameterProjection (D.universalDivisor.subschemeι w) ∉ Z := by
  obtain ⟨W, hW, hflat, hav⟩ := exists_flat_parameterOpen_avoiding_finite D Z hZ
    (fun x => exists_rationalPoint_chart_of_generates D hgen x (hZc x x.property))
  obtain ⟨U, hU, hsm⟩ := exists_smooth_parameterOpen_of_surj_evalVector_away
    D W hW hflat hnr hX Z
      (fun x _ hx w _ he => hav ((D.universalDivisorSchemeOver W).ι w) w.property (he ▸ hx)) hjet
  have := D.irreducibleSpace_parameterBase
  have hinter : ((U ⊓ W : D.parameterBase.Opens) : Set D.parameterBase).Nonempty := by
    obtain ⟨y, -, hy⟩ := (IrreducibleSpace.isIrreducible_univ D.parameterBase).2
      (U : Set D.parameterBase) (W : Set D.parameterBase) U.isOpen W.isOpen
      (let ⟨y, hy⟩ := hU; ⟨y, trivial, hy⟩) (let ⟨y, hy⟩ := hW; ⟨y, trivial, hy⟩)
    exact ⟨y, hy⟩
  exact ⟨U ⊓ W, hinter, fun w hw => hsm hw.1, fun w hw => hav w hw.2⟩

#print axioms exists_smooth_parameterOpen_avoiding_finite
#print axioms exists_rationalPoint_chart_of_generates
#print axioms exists_flat_parameterOpen_avoiding_finite
#print axioms avoids_rational_point_over_rationalPointOpen
#print axioms exists_smooth_parameterOpen_of_surj_evalVector_away

end HartshorneC
