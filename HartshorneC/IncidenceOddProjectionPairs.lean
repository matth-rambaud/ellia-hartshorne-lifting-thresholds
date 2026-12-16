module

public import HartshorneC.IncidenceOddProjection
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.AtPointCriteria
public import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedImmersionAtUnramifiedPoint
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.ImmersionClosure
public import StacksFrontier.Topology.Dimension.NowhereDense
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension

/-! The locus of distinct pairs for a finite morphism that is a closed
immersion over a nonempty open of its image. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false

/-- The complement of the diagonal in the fibre product of a separated
morphism with itself. -/
def projectionPairOpen {X Y : Scheme} (f : X ⟶ Y) [IsSeparated f] :
    (pullback f f).Opens :=
  ⟨(Set.range (pullback.diagonal f))ᶜ,
    (pullback.diagonal f).isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The first projection from the scheme of distinct pairs. -/
def projectionPairFst {X Y : Scheme} (f : X ⟶ Y) [IsSeparated f] :
    (projectionPairOpen f).toScheme ⟶ X :=
  (projectionPairOpen f).ι ≫ pullback.fst f f

/-- The second projection from the scheme of distinct pairs. -/
def projectionPairSnd {X Y : Scheme} (f : X ⟶ Y) [IsSeparated f] :
    (projectionPairOpen f).toScheme ⟶ X :=
  (projectionPairOpen f).ι ≫ pullback.snd f f

/-- Points with distinct projections and equal images lift to the
off-diagonal fibre product. -/
theorem exists_projectionPair_of_ne_of_eq {X Y : Scheme} (f : X ⟶ Y) [IsSeparated f]
    {x y : X} (hne : x ≠ y) (he : f x = f y) :
    ∃ z : (projectionPairOpen f).toScheme,
      projectionPairFst f z = x ∧ projectionPairSnd f z = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := f) x y he
  refine ⟨⟨z, ?_⟩, hz₁, hz₂⟩
  rintro ⟨a, rfl⟩
  have ha₁ : pullback.fst f f (pullback.diagonal f a) = a := by
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl
  have ha₂ : pullback.snd f f (pullback.diagonal f a) = a := by
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]; rfl
  exact hne (hz₁.symm.trans (ha₁.trans (ha₂.symm.trans hz₂)))

/-- Off-diagonal pairs lie over the complement of any target open where
the morphism restricts to a closed immersion. -/
theorem range_projectionPairFst_subset_compl {X Y : Scheme} (f : X ⟶ Y)
    [IsSeparated f] (U : Y.Opens) [IsClosedImmersion (f ∣_ U)] :
    Set.range (projectionPairFst f) ⊆ ((f ⁻¹ᵁ U : X.Opens) : Set X)ᶜ := by
  rintro _ ⟨z, rfl⟩ hz
  let V := f ⁻¹ᵁ U
  let W := (pullback.fst f f) ⁻¹ᵁ V
  have h₁ : Set.range (W.ι ≫ pullback.fst f f) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact w.property
  have h₂ : Set.range (W.ι ≫ pullback.snd f f) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    change f (pullback.snd f f w.val) ∈ U
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    exact w.property
  let a := IsOpenImmersion.lift V.ι (W.ι ≫ pullback.fst f f) h₁
  let b := IsOpenImmersion.lift V.ι (W.ι ≫ pullback.snd f f) h₂
  have ha : a ≫ V.ι = W.ι ≫ pullback.fst f f := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ V.ι = W.ι ≫ pullback.snd f f := IsOpenImmersion.lift_fac _ _ _
  have he : a = b := by
    apply (cancel_mono (f ∣_ U)).mp
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, Category.assoc, morphismRestrict_ι f U,
      ← Category.assoc, ← Category.assoc, ha, hb,
      Category.assoc, Category.assoc, pullback.condition]
  have hw : (a ≫ V.ι) ≫ pullback.diagonal f = W.ι := by
    apply pullback.hom_ext
    · simp [Category.assoc, ha]
    · simp [Category.assoc, he, hb]
  apply z.property
  refine ⟨(a ≫ V.ι) ⟨z.val, hz⟩, ?_⟩
  rw [← Scheme.Hom.comp_apply, hw]
  rfl

/-- A finite morphism on an irreducible surface has at most a
one-dimensional distinct-pair scheme if it is a closed immersion over
an open of the target meeting its image. -/
theorem topologicalKrullDim_projectionPairOpen_le_one {X Y : Scheme}
    [IrreducibleSpace X] [NoetherianSpace X] [IsLocallyNoetherian Y]
    (hdim : topologicalKrullDim X = 2) (f : X ⟶ Y) [IsFinite f]
    (U : Y.Opens) [IsClosedImmersion (f ∣_ U)] (hU : ((f ⁻¹ᵁ U : X.Opens) : Set X).Nonempty) :
    topologicalKrullDim (projectionPairOpen f).toScheme ≤ 1 := by
  let g := projectionPairFst f
  have : NoetherianSpace (pullback f f : Scheme) := by
    let h : (pullback f f : Scheme) ⟶ X := pullback.fst f f
    have : IsFinite h := inferInstance
    let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have := LocallyOfFiniteType.isLocallyNoetherian h
    have := QuasiCompact.compactSpace_of_compactSpace h
    let _ : IsNoetherian (pullback f f : Scheme) := ⟨⟩
    infer_instance
  have : NoetherianSpace (projectionPairOpen f).toScheme :=
    (projectionPairOpen f).ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact g := quasiCompact_of_compactSpace g
  have : LocallyQuasiFinite g := by
    unfold g projectionPairFst
    infer_instance
  have : LocallyQuasiFinite g.toImage := by
    have : LocallyQuasiFinite (g.toImage ≫ g.imageι) := by
      rw [g.toImage_imageι]
      infer_instance
    exact LocallyQuasiFinite.of_comp g.toImage g.imageι
  have hrange : Set.range g.imageι ⊆ ((f ⁻¹ᵁ U : X.Opens) : Set X)ᶜ := by
    rw [Scheme.Hom.range_imageι g]
    exact closure_minimal (range_projectionPairFst_subset_compl f U)
      (f ⁻¹ᵁ U).isOpen.isClosed_compl
  have hd : topologicalKrullDim (projectionPairOpen f).toScheme ≤ topologicalKrullDim g.image :=
    Topology.topologicalKrullDim_le_of_continuous_of_specializes_injective g.toImage.base
      g.toImage.continuous (fun _ _ h he => g.toImage.eq_of_specializes h he)
  refine hd.trans ?_
  have hi := g.imageι.isClosedEmbedding.isEmbedding.isInducing
  let j : g.image → ↥(((f ⁻¹ᵁ U : X.Opens) : Set X)ᶜ) := fun y => ⟨g.imageι y, hrange ⟨y, rfl⟩⟩
  have hj : Continuous j := Continuous.subtype_mk hi.continuous _
  refine (Topology.IsInducing.of_comp hj continuous_subtypeVal hi).topologicalKrullDim_le.trans ?_
  have hclosed := (f ⁻¹ᵁ U).isOpen.isClosed_compl
  refine IsNowhereDense.topologicalKrullDim_le_of_le_natCast_succ ?_ hclosed 1 (by rw [hdim]; rfl)
  rw [hclosed.isNowhereDense_iff, interior_eq_empty_iff_dense_compl, compl_compl]
  exact (f ⁻¹ᵁ U).isOpen.dense hU

/-- A single closed, unramified singleton fibre suffices to bound the scheme
of distinct pairs for a finite morphism from an irreducible surface. -/
theorem topologicalKrullDim_projectionPairOpen_le_one_of_singleton {k : Type}
    [Field k] [IsAlgClosed k] {X Y : Scheme} [IrreducibleSpace X] [NoetherianSpace X]
    (hdim : topologicalKrullDim X = 2) (f : X ⟶ Y) [IsFinite f] (q : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType q] (x : X) (hx : IsClosed ({x} : Set X))
    (hunr : UnramifiedAt f x) (hfib : f.base ⁻¹' {f x} = {x}) :
    topologicalKrullDim (projectionPairOpen f).toScheme ≤ 1 := by
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨U, hU, hclosed⟩ :=
    exists_isOpen_restrict_isClosedImmersion_of_unramifiedAt f q x hx hunr hfib
  exact topologicalKrullDim_projectionPairOpen_le_one hdim f U ⟨x, hU⟩

open Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace
open IsLocalRing
attribute [local instance] MvPolynomial.gradedAlgebra

/-- If the germs of the ratios on one standard chart generate the maximal
ideal at a closed point, the four-section morphism is unramified there. -/
theorem unramifiedAt_projectionOfSections_of_span_ratios {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] (s : Fin 4 → Γ(L, ⊤))
    (hs : GeneratesStalks s) [LocallyOfFiniteType (projectionOfSections f s hs)]
    (x : X) (hx : IsClosed ({x} : Set X)) (i : Fin 4) (hi : x ∈ nvCover s i)
    (hspan : Ideal.span (Set.range fun j : {j : Fin 4 // j ≠ i} =>
      (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val)) =
        maximalIdeal (X.presheaf.stalk x)) :
    UnramifiedAt (projectionOfSections f s hs) x := by
  let F := projectionOfSections f s hs
  let π := (projectionSpaceIso (.of k)).hom ≫ projectiveSpaceOver.toIntegralAtUniverse 3 (Spec (.of k))
  let g := toProjectiveSpaceAtUniverse s hs
  have hFg : F ≫ π = g := by
    simp [F, π, g, projectionOfSections]
  let W := Proj.basicOpen (coordGrading 3) (MvPolynomial.X i)
  have hpin : (nvCover s i).ι ≫ g = chartHom s i := ι_toProjectiveSpaceAtUniverse s hs i
  have hpre : nvCover s i ≤ g ⁻¹ᵁ W := nvCover_le_preimage_basicOpen s g i hpin
  have hgx : g x ∈ W := hpre hi
  have hA : Ideal.map (F.stalkMap x).hom (maximalIdeal ((P3 (.of k)).presheaf.stalk (F x))) =
      maximalIdeal (X.presheaf.stalk x) := by
    refine le_antisymm (by rw [Ideal.map_le_iff_le_comap, maximalIdeal_comap]) ?_
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    let a : Γ(projectiveSpaceAtUniverse 3, W) :=
      (Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom (coordFrac i j.val)
    have hratio := appLE_coordFrac_chart s g i j.val hpin
    change g.appLE W (nvCover s i) hpre a = ratio s i j.val at hratio
    let r := (projectiveSpaceAtUniverse 3).presheaf.germ W (g x) hgx a
    have hr : (g.stalkMap x).hom r =
        (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val) := by
      exact (germ_appLE g hpre x hi hgx a).symm.trans (congrArg _ hratio)
    have hrg : r ∈ maximalIdeal ((projectiveSpaceAtUniverse 3).presheaf.stalk (g x)) := by
      rw [← maximalIdeal_comap (g.stalkMap x).hom, Ideal.mem_comap, hr, ← hspan]
      exact Ideal.subset_span ⟨j, rfl⟩
    change (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val) ∈ _
    rw [← hr]
    have hm (l : X ⟶ projectiveSpaceAtUniverse 3) (hl : F ≫ π = l)
        (v : (projectiveSpaceAtUniverse 3).presheaf.stalk (l x))
        (hv : v ∈ maximalIdeal _) :
        (l.stalkMap x).hom v ∈
          Ideal.map (F.stalkMap x).hom (maximalIdeal ((P3 (.of k)).presheaf.stalk (F x))) := by
      subst l
      rw [Scheme.Hom.stalkMap_comp, ConcreteCategory.comp_apply]
      apply Ideal.mem_map_of_mem
      change v ∈ maximalIdeal ((projectiveSpaceAtUniverse 3).presheaf.stalk (π (F x))) at hv
      rw [← maximalIdeal_comap (π.stalkMap (F x)).hom, Ideal.mem_comap] at hv
      exact hv
    exact hm g hFg r hrg
  have hcomp : LocallyOfFiniteType (F ≫ structureMap (.of k)) := by
    rw [projectionOfSections_structure f s hs]
    infer_instance
  have hres : IsIso (F.residueFieldMap x) :=
    isIso_residueFieldMap_of_isClosed F (structureMap (.of k)) x hx
  let : Algebra ((P3 (.of k)).residueField (F x)) (X.residueField x) :=
    (F.residueFieldMap x).hom.toAlgebra
  have hb : Function.Bijective (F.residueFieldMap x).hom :=
    ConcreteCategory.bijective_of_isIso (F.residueFieldMap x)
  have hfin : Module.Finite ((P3 (.of k)).residueField (F x)) (X.residueField x) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) hb.surjective
  have hsep : Algebra.IsSeparable ((P3 (.of k)).residueField (F x)) (X.residueField x) :=
    Algebra.IsSeparable.of_bijective_algebraMap hb
  have hB : letI := (F.residueFieldMap x).hom.toAlgebra
      Module.Finite ((P3 (.of k)).residueField (F x)) (X.residueField x) ∧
      Algebra.IsSeparable ((P3 (.of k)).residueField (F x)) (X.residueField x) := ⟨hfin, hsep⟩
  exact ((unramifiedAt_tfae F x).out 7 1).1 (And.intro hA hB)

#print axioms unramifiedAt_projectionOfSections_of_span_ratios
#print axioms topologicalKrullDim_projectionPairOpen_le_one_of_singleton
#print axioms exists_projectionPair_of_ne_of_eq
#print axioms topologicalKrullDim_projectionPairOpen_le_one

end HartshorneC
