module

public import HartshorneC.PinchOddDescentField
public import HartshorneC.OddWittMove
public import Mathlib.RingTheory.Etale.Field

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.OddSplit

/-- An isomorphism of source schemes preserves the embedded lifting problem. -/
theorem flatEmbeddedLift_comp_sourceIso
    {R k : CommRingCat} {C T : Scheme} {i : C ⟶ P3 k} {red : R ⟶ k}
    (e : T ≅ C) (h : HasFlatEmbeddedLift i red) :
    HasFlatEmbeddedLift (e.hom ≫ i) red := by
  obtain ⟨X, j, u, hj, hjflat, hp⟩ := h
  have he : IsPullback e.hom (e.hom ≫ i) i (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  exact ⟨X, j, e.hom ≫ u, hj, hjflat, by simpa using he.paste_horiz hp⟩

/-- Restricting the ground field of an integral smooth curve through a finite
separable extension preserves integrality and smooth relative dimension one.
Pairwise disjoint conjugates give the prime-field closed immersion and one
Witt-obstructed conjugate prevents lifts modulo the prime squared. -/
theorem primeField_integralCurve_no_zmod_square_of_disjoint_conjugates
    (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k]
    [CharP k p] [PerfectRing k p] [Algebra (ZMod p) K] [Algebra (ZMod p) k]
    [FiniteDimensional (ZMod p) K] [Algebra.IsSeparable (ZMod p) K] [Normal (ZMod p) k]
    {C : Scheme} [IsIntegral C] (i : C ⟶ P3 (.of K)) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ structureMap (.of K))]
    (ι : K →ₐ[ZMod p] k)
    (hd : Pairwise fun σ τ : K →ₐ[ZMod p] k =>
      Disjoint (Set.range (conjugateEmbedding i σ.toRingHom))
        (Set.range (conjugateEmbedding i τ.toRingHom)))
    (hn : ¬ HasFlatEmbeddedLift (conjugateEmbedding i ι.toRingHom)
      (CommRingCat.ofHom (OddLegendre.wittReduction p k))) :
    let j := i ≫ ambientMap (CommRingCat.ofHom (algebraMap (ZMod p) K))
    Nonempty C ∧ IsIntegral C ∧ IsClosedImmersion j ∧
      SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod p))) ∧
      ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift j (CommRingCat.ofHom q) := by
  let a := CommRingCat.ofHom (algebraMap (ZMod p) K)
  have : Smooth (i ≫ structureMap (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨hcl, _, hnl⟩ := primeField_no_zmod_square_of_disjoint_conjugates p K k i ι hd hn
  refine ⟨inferInstance, inferInstance, hcl, ?_, hnl⟩
  have hEtale : Algebra.Etale (ZMod p) K :=
    ⟨Algebra.FormallyEtale.of_isSeparable (ZMod p) K,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have he : Etale (Spec.map a) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2
      (RingHom.etale_algebraMap.2 hEtale)
  have hdim := smoothOfRelativeDimension_comp (n := 1) (m := 0)
    (i ≫ structureMap (.of K)) (Spec.map a)
  change SmoothOfRelativeDimension 1 ((i ≫ ambientMap a) ≫ structureMap (.of (ZMod p)))
  simpa only [Nat.add_zero, Category.assoc, ambientMap_structure] using hdim

/-- If one conjugate is isomorphic as an embedded curve to a projective
translate of the Witt-obstructed curve, the obstruction descends. -/
theorem primeField_integralCurve_no_zmod_square_of_translate
    (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k]
    [CharP k p] [PerfectRing k p] [Algebra (ZMod p) K] [Algebra (ZMod p) k]
    [FiniteDimensional (ZMod p) K] [Algebra.IsSeparable (ZMod p) K] [Normal (ZMod p) k]
    {C T : Scheme} [IsIntegral C] (i : C ⟶ P3 (.of K)) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ structureMap (.of K))]
    (ι : K →ₐ[ZMod p] k)
    (hd : Pairwise fun σ τ : K →ₐ[ZMod p] k =>
      Disjoint (Set.range (conjugateEmbedding i σ.toRingHom))
        (Set.range (conjugateEmbedding i τ.toRingHom)))
    (t : T ⟶ P3 (.of k)) (M : Matrix.GeneralLinearGroup (Fin 4) k)
    (e : T ≅ pullback (i ≫ structureMap (.of K))
      (Spec.map (CommRingCat.ofHom ι.toRingHom)))
    (he : e.hom ≫ conjugateEmbedding i ι.toRingHom = t ≫ (OddGrid.move (.of k) M).hom)
    (hn : ¬ HasFlatEmbeddedLift t (CommRingCat.ofHom (OddLegendre.wittReduction p k))) :
    let j := i ≫ ambientMap (CommRingCat.ofHom (algebraMap (ZMod p) K))
    Nonempty C ∧ IsIntegral C ∧ IsClosedImmersion j ∧
      SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod p))) ∧
      ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift j (CommRingCat.ofHom q) := by
  apply primeField_integralCurve_no_zmod_square_of_disjoint_conjugates p K k i ι hd
  intro hl
  have ht := flatEmbeddedLift_comp_sourceIso e hl
  rw [he] at ht
  exact OddGrid.no_witt_lift_any_translate p k t hn M ht

#print axioms primeField_integralCurve_no_zmod_square_of_translate

end HartshorneC.OddSplit
