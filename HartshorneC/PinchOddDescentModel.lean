module

public import HartshorneC.PinchOddDescentCurve
public import HartshorneC.ProjectiveModel
public import StacksFrontier.AlgebraicGeometry.Limits.AdjoinFinsetSystem
public import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel
public import Mathlib.RingTheory.IntegralDomain
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothConnectedComponents
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology

namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false

private theorem proper_structureMap (R : CommRingCat) : IsProper (structureMap R) := by
  rw [← projectiveModelIso_hom_structure]
  infer_instance


/-- A projective closed immersion over an algebraic extension of a finite
field is defined over a finite subextension. -/
theorem exists_finite_model_closedImmersion
    (F k : Type) [Field F] [Finite F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]
    {T : Scheme} (t : T ⟶ P3 (.of k)) [IsClosedImmersion t] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Finite K)
      (ι : K →ₐ[F] k) (C : Scheme) (i : C ⟶ P3 (.of K)) (v : T ⟶ C),
      IsClosedImmersion i ∧ IsPullback v t i (ambientMap (CommRingCat.ofHom ι.toRingHom)) := by
  classical
  let f := structureMap (CommRingCat.of F)
  have : IsProper f := proper_structureMap _
  let D := AdjoinFinset.bcDiagram F k f
  let c := AdjoinFinset.bcCone F k f
  let hc : IsLimit c := AdjoinFinset.isLimitBcCone F k f
  let g := CommRingCat.ofHom (algebraMap F k)
  let E : P3 (.of k) ≅ c.pt := (ambientMap_cartesian g).flip.isoPullback
  let Z : Over c.pt := Over.mk (t ≫ E.hom)
  have : IsClosedImmersion Z.hom := inferInstanceAs (IsClosedImmersion (t ≫ E.hom))
  have : IsProper (E.inv ≫ structureMap (.of k)) := by
    have := proper_structureMap (CommRingCat.of k)
    infer_instance
  have : IsLocallyNoetherian c.pt := LocallyOfFiniteType.isLocallyNoetherian
    (E.inv ≫ structureMap (.of k))
  have : ∀ i j (e : i ⟶ j), IsAffineHom (D.map e) :=
    fun _ _ e => AdjoinFinset.bcDiagram_isAffineHom F k f e
  have : ∀ s, CompactSpace (D.obj s) :=
    fun s => (AdjoinFinset.bcDiagram_compactSpace_and_quasiSeparatedSpace F k f s).1
  have : ∀ s, QuasiSeparatedSpace (D.obj s) :=
    fun s => (AdjoinFinset.bcDiagram_compactSpace_and_quasiSeparatedSpace F k f s).2
  obtain ⟨s, Y, hY, ⟨e⟩⟩ :=
    exists_closedImmersion_model_of_isLimit D c hc Z (show FinitePresentation Z.hom from ⟨inferInstance, inferInstance, inferInstance⟩)
  let A := Algebra.adjoin F (s.unop : Set k)
  have hfin : Module.Finite F A := Algebra.finite_adjoin_of_finite_of_isIntegral
    s.unop.finite_toSet (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite A := Module.finite_of_finite F
  let : Field A := (Finite.isField_of_domain A).toField
  let a := CommRingCat.ofHom (algebraMap F A)
  let I : P3 (.of A) ≅ D.obj s := (ambientMap_cartesian a).flip.isoPullback
  let ι : A →ₐ[F] k := (Algebra.adjoin F (s.unop : Set k)).val
  let i := Y.hom ≫ I.inv
  have hcl : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (Y.hom ≫ I.inv))
  let v : T ⟶ Y.left := e.hom.left ≫ pullback.fst Y.hom (c.π.app s)
  have hs : E.hom ≫ c.π.app s = ambientMap (CommRingCat.ofHom ι.toRingHom) ≫ I.hom := by
    apply pullback.hom_ext
    · change (E.hom ≫ AdjoinFinset.bcProj F k f s) ≫ pullback.fst (Spec.map a) f =
        (ambientMap (CommRingCat.ofHom ι.toRingHom) ≫ I.hom) ≫ pullback.fst (Spec.map a) f
      rw [Category.assoc, AdjoinFinset.bcProj_fst, ← Category.assoc,
        IsPullback.isoPullback_hom_fst, Category.assoc,
        IsPullback.isoPullback_hom_fst, ambientMap_structure]
    · change (E.hom ≫ AdjoinFinset.bcProj F k f s) ≫ pullback.snd (Spec.map a) f =
        (ambientMap (CommRingCat.ofHom ι.toRingHom) ≫ I.hom) ≫ pullback.snd (Spec.map a) f
      rw [Category.assoc, AdjoinFinset.bcProj_snd,
        IsPullback.isoPullback_hom_snd, Category.assoc,
        IsPullback.isoPullback_hom_snd, ← ambientMap_comp]
      rfl
  refine ⟨A, inferInstance, inferInstance, inferInstance, ι, Y.left, i, v, hcl, ?_⟩
  let u := (Over.forget c.pt).mapIso e
  refine (IsPullback.of_hasPullback Y.hom (c.π.app s)).of_iso u.symm (Iso.refl _)
    E.symm I.symm ?_ ?_ ?_ ?_
  · simp [v, u]
  · have hw := Over.w e.inv
    change e.inv.left ≫ t ≫ E.hom = pullback.snd Y.hom (c.π.app s) at hw
    change pullback.snd Y.hom (c.π.app s) ≫ E.inv = e.inv.left ≫ t
    rw [← hw]; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp [i]
  · simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] using
      congrArg (fun z => E.inv ≫ z ≫ I.inv) hs

/-- The finite-field model of a smooth integral curve has the same
nonemptiness, integrality, and relative dimension. -/
theorem finite_model_isIntegral_smoothOfRelativeDimension
    {K k : Type} [Field K] [Field k] (ι : K →+* k)
    {C T : Scheme} (i : C ⟶ P3 (.of K)) (t : T ⟶ P3 (.of k)) (v : T ⟶ C)
    (h : IsPullback v t i (ambientMap (CommRingCat.ofHom ι)))
    [IsIntegral T] [SmoothOfRelativeDimension 1 (t ≫ structureMap (.of k))] :
    Nonempty C ∧ IsIntegral C ∧ SmoothOfRelativeDimension 1 (i ≫ structureMap (.of K)) := by
  let a := CommRingCat.ofHom ι
  let : Algebra K k := ι.toAlgebra
  obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff a).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (Spec.map a) := ⟨⟨hs, hf⟩, inferInstance⟩
  let j := i ≫ structureMap (.of K)
  let t' := t ≫ structureMap (.of k)
  have hp : IsPullback v t' j (Spec.map a) := h.paste_vert (ambientMap_cartesian a)
  have hv : Surjective v := MorphismProperty.of_isPullback (P := @Surjective) hp.flip hs
  obtain ⟨z⟩ := (inferInstance : Nonempty T)
  have : Nonempty C := ⟨v z⟩
  have : Smooth t' := SmoothOfRelativeDimension.smooth 1 t'
  have : Smooth j := MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    hp.flip hc inferInstance
  have : IrreducibleSpace C := hv.surj.irreducibleSpace v.continuous
  have : IsReduced C := isReduced_of_smooth j
  have hI : IsIntegral C := (isIntegral_iff_irreducibleSpace_and_isReduced C).2
    ⟨inferInstance, inferInstance⟩
  obtain ⟨U, hz, n, hn⟩ := exists_fiberDimensionAt_eq_of_smooth j (v z)
  have hj : SmoothOfRelativeDimension n j :=
    Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq j n fun x =>
      ((isLocallyConstant_fiberDimensionAt_of_smooth j).apply_eq_of_isPreconnected
        isPreconnected_univ (Set.mem_univ x) (Set.mem_univ (v z))).trans (hn _ hz)
  have ht : SmoothOfRelativeDimension n t' :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback hp hj
  have hn1 : n = 1 := by
    exact_mod_cast (fiberDimensionAt_eq_of_smoothOfRelativeDimension t' n z).symm.trans
      (fiberDimensionAt_eq_of_smoothOfRelativeDimension t' 1 z)
  exact ⟨inferInstance, hI, hn1 ▸ hj⟩

#print axioms exists_finite_model_closedImmersion
#print axioms finite_model_isIntegral_smoothOfRelativeDimension

end HartshorneC.OddSplit
