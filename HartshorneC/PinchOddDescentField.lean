module

public import HartshorneC.PinchOddDescentSplit
public import StacksFrontier.FieldTheory.SeparableTensorSplitting

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HartshorneC.OddSplit

/-- A finite separable field extension splits over a normal extension
containing an embedding of it, with one summand per embedding. -/
theorem isPullback_sigmaDesc_spec_embeddings
    (F K k : Type) [Field F] [Field K] [Field k] [Algebra F K] [Algebra F k]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] [Normal F k]
    (ι : K →ₐ[F] k) :
    IsPullback (Limits.Sigma.desc (fun σ : K →ₐ[F] k =>
        Spec.map (CommRingCat.ofHom σ.toRingHom)))
      (Limits.Sigma.desc (fun _ : K →ₐ[F] k => 𝟙 (Spec (.of k))))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))
      (Spec.map (CommRingCat.ofHom (algebraMap F k))) := by
  classical
  let : Fintype (K →ₐ[F] k) := minpoly.AlgHom.fintype F K k
  let e := Stacks.FieldTheory.tensorPiEquiv' F K k ι
  let E := asIso (sigmaSpec fun _ : K →ₐ[F] k => CommRingCat.of k) ≪≫
    Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso e.toRingEquiv).op ≪≫
    (pullbackSpecIso F K k).symm
  have hf : E.hom ≫ pullback.fst _ _ =
      Limits.Sigma.desc (fun σ : K →ₐ[F] k => Spec.map (CommRingCat.ofHom σ.toRingHom)) := by
    apply Limits.Sigma.hom_ext
    intro σ
    simp only [E, Iso.trans_hom, asIso_hom, Category.assoc, ι_sigmaSpec_assoc,
      Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom, pullbackSpecIso_inv_fst,
      Limits.Sigma.ι_comp_desc]
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    change e (x ⊗ₜ[F] (1 : k)) σ = σ x
    simp [e]
  have hs : E.hom ≫ pullback.snd _ _ =
      Limits.Sigma.desc (fun _ : K →ₐ[F] k => 𝟙 (Spec (.of k))) := by
    apply Limits.Sigma.hom_ext
    intro σ
    simp only [E, Iso.trans_hom, asIso_hom, Category.assoc, ι_sigmaSpec_assoc,
      Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom, pullbackSpecIso_inv_snd,
      Limits.Sigma.ι_comp_desc]
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    change e ((1 : K) ⊗ₜ[F] x) σ = x
    simp [e]
  rw [← hf, ← hs]
  exact (IsPullback.of_hasPullback _ _).of_iso E.symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- The projective immersion after extending scalars along an embedding of
the coefficient field. -/
def conjugateEmbedding {K k : Type} [Field K] [Field k]
    {C : Scheme} (i : C ⟶ P3 (.of K)) (σ : K →+* k) :
    pullback (i ≫ structureMap (.of K)) (Spec.map (CommRingCat.ofHom σ)) ⟶ P3 (.of k) :=
  (ambientMap_cartesian (CommRingCat.ofHom σ)).lift
    (pullback.fst _ _ ≫ i) (pullback.snd _ _)
    (by simpa only [Category.assoc] using pullback.condition)

theorem conjugateEmbedding_cartesian {K k : Type} [Field K] [Field k]
    {C : Scheme} (i : C ⟶ P3 (.of K)) (σ : K →+* k) :
    IsPullback (pullback.fst _ _) (conjugateEmbedding i σ) i
      (ambientMap (CommRingCat.ofHom σ)) := by
  refine IsPullback.of_bot ?_ ?_ (ambientMap_cartesian (CommRingCat.ofHom σ))
  · unfold conjugateEmbedding
    rw [IsPullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  · unfold conjugateEmbedding
    rw [IsPullback.lift_fst]

/-- Restricting the ground field of a finite-field curve gives the desired
prime-field embedding when its conjugate embeddings have disjoint images.
It suffices for one scalar conjugate to have a Witt obstruction. -/
theorem primeField_no_zmod_square_of_disjoint_conjugates
    (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k]
    [CharP k p] [PerfectRing k p] [Algebra (ZMod p) K] [Algebra (ZMod p) k]
    [FiniteDimensional (ZMod p) K] [Algebra.IsSeparable (ZMod p) K] [Normal (ZMod p) k]
    {C : Scheme} (i : C ⟶ P3 (.of K)) [IsClosedImmersion i]
    [Smooth (i ≫ structureMap (.of K))]
    (ι : K →ₐ[ZMod p] k)
    (hd : Pairwise fun σ τ : K →ₐ[ZMod p] k =>
      Disjoint (Set.range (conjugateEmbedding i σ.toRingHom))
        (Set.range (conjugateEmbedding i τ.toRingHom)))
    (hn : ¬ HasFlatEmbeddedLift (conjugateEmbedding i ι.toRingHom)
      (CommRingCat.ofHom (OddLegendre.wittReduction p k))) :
    let j := i ≫ ambientMap (CommRingCat.ofHom (algebraMap (ZMod p) K))
    IsClosedImmersion j ∧ Smooth (j ≫ structureMap (.of (ZMod p))) ∧
      ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift j (CommRingCat.ofHom q) := by
  classical
  let : Fintype (K →ₐ[ZMod p] k) := minpoly.AlgHom.fintype (ZMod p) K k
  let a := CommRingCat.ofHom (algebraMap (ZMod p) K)
  let b := CommRingCat.ofHom (algebraMap (ZMod p) k)
  let j := fun σ : K →ₐ[ZMod p] k => conjugateEmbedding i σ.toRingHom
  have hc : ∀ σ, IsClosedImmersion (j σ) := fun σ =>
    MorphismProperty.of_isPullback (conjugateEmbedding_cartesian i σ.toRingHom) inferInstance
  have hs : ∀ σ, Smooth (j σ ≫ structureMap (.of k)) := fun σ =>
    MorphismProperty.of_isPullback
      ((conjugateEmbedding_cartesian i σ.toRingHom).paste_vert
        (ambientMap_cartesian (CommRingCat.ofHom σ.toRingHom))) inferInstance
  have hb (σ : K →ₐ[ZMod p] k) :
      j σ ≫ structureMap (.of k) = pullback.snd (i ≫ structureMap (.of K))
        (Spec.map (CommRingCat.ofHom σ.toRingHom)) := by
    exact IsPullback.lift_snd _ _ _ _
  have ha (σ : K →ₐ[ZMod p] k) :
      a ≫ CommRingCat.ofHom σ.toRingHom = b := by
    ext x
    exact σ.commutes x
  have hcomm (σ : K →ₐ[ZMod p] k) :
      pullback.fst (i ≫ structureMap (.of K)) (Spec.map (CommRingCat.ofHom σ.toRingHom)) ≫
        i ≫ ambientMap a = j σ ≫ ambientMap b := by
    rw [← Category.assoc, (conjugateEmbedding_cartesian i σ.toRingHom).w,
      Category.assoc, ← ambientMap_comp, ha σ]
  have hp := isPullback_ambient_of_splitBase a b i _
    (isPullback_sigmaDesc_spec_embeddings (ZMod p) K k ι) j hb hcomm
  exact primeField_no_zmod_square_of_witt_summand p k (i ≫ ambientMap a) j
    (algebraMap (ZMod p) k) _ hp hd ι hn

#print axioms primeField_no_zmod_square_of_disjoint_conjugates

end HartshorneC.OddSplit
