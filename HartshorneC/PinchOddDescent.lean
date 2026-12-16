module

public import HartshorneC.OddComponent
public import StacksFrontier.AlgebraicGeometry.Descent.SmoothFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Descent.ClosedImmersionFpqcDescent

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.OddSplit

private theorem fieldExtensionCover {k K : Type} [Field k] [Field K] (φ : k →+* K) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (Spec.map (CommRingCat.ofHom φ)) := by
  let : Algebra k K := φ.toAlgebra
  obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ)).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact ⟨⟨hs, hf⟩, inferInstance⟩

/-- A smooth closed immersion and a Witt-obstructed component in its scalar
extension give a smooth closed immersion over the prime field with no lift
modulo the prime squared. -/
theorem primeField_no_zmod_square_of_witt_component
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    {C Y T : Scheme} (i : C ⟶ P3 (.of (ZMod p))) (j : Y ⟶ P3 (.of k))
    (φ : ZMod p →+* k) (v : Y ⟶ C)
    (hc : IsPullback v j i (ambientMap (CommRingCat.ofHom φ)))
    [IsClosedImmersion j] [Smooth (j ≫ structureMap (.of k))]
    (e : T ⟶ Y) [IsOpenImmersion e] (he : IsClosed (Set.range e))
    (hn : ¬ HasFlatEmbeddedLift (e ≫ j) (CommRingCat.ofHom (OddLegendre.wittReduction p k))) :
    IsClosedImmersion i ∧ Smooth (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  let f := CommRingCat.ofHom φ
  have h := (ambientMap_cartesian f).flip
  obtain ⟨⟨hs, hf⟩, hqc⟩ := fieldExtensionCover φ
  have hcover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (ambientMap f) := ⟨⟨MorphismProperty.of_isPullback h hs,
        MorphismProperty.of_isPullback h hf⟩, MorphismProperty.of_isPullback h hqc⟩
  refine ⟨?_, ?_, no_zmod_square_of_witt_component p k i j φ v hc e he hn⟩
  · exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @IsClosedImmersion) hc.flip hcover inferInstance
  · exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (hc.paste_vert (ambientMap_cartesian (CommRingCat.ofHom φ))).flip (fieldExtensionCover φ) inferInstance

/-- An ambient automorphism over the lifting ring transports a flat
embedded lift to the translated special fibre. -/
theorem flatEmbeddedLift_comp_of_ambientIso
    {R k : CommRingCat} {C : Scheme} {i : C ⟶ P3 k} {red : R ⟶ k}
    (g : P3 k ≅ P3 k) (G : P3 R ≅ P3 R)
    (hred : ambientMap red ≫ G.hom = g.hom ≫ ambientMap red)
    (hbase : G.hom ≫ structureMap R = structureMap R)
    (h : HasFlatEmbeddedLift i red) :
    HasFlatEmbeddedLift (i ≫ g.hom) red := by
  obtain ⟨X, j, u, hj, hjflat, hp⟩ := h
  have ha : IsPullback (ambientMap red) g.hom G.hom (ambientMap red) :=
    IsPullback.of_vert_isIso ⟨hred⟩
  refine ⟨X, j ≫ G.hom, u, inferInstance, ?_, hp.paste_vert ha⟩
  rwa [Category.assoc, hbase]

#print axioms primeField_no_zmod_square_of_witt_component
#print axioms flatEmbeddedLift_comp_of_ambientIso

end HartshorneC.OddSplit
