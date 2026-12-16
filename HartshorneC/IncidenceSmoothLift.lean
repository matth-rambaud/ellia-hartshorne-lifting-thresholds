module

public import HartshorneC.ProjectiveModel
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Field.ZMod
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

/-! Smoothness of flat embedded lifts modulo four. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

/-- A smooth closed embedded lift with the specified special fibre. -/
def HasSmoothEmbeddedLift {k : CommRingCat} {C : Scheme} (i : C ⟶ P3 k)
    {R : CommRingCat} (red : R ⟶ k) : Prop :=
  ∃ (X : Scheme) (j : X ⟶ P3 R) (u : C ⟶ X),
    IsClosedImmersion j ∧ Smooth (j ≫ structureMap R) ∧ IsPullback u i j (ambientMap red)

private theorem smooth_structureMap (R : CommRingCat) : Smooth (structureMap R) := by
  rw [← projectiveModelIso_hom_structure,
    ← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  let := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R 3
  infer_instance

private theorem zmod_four_ringHom_factor {K : Type*} [Field K]
    (red : ZMod 4 →+* ZMod 2) (f : ZMod 4 →+* K) :
    ∃ g : ZMod 2 →+* K, g.comp red = f := by
  have hfour : (4 : K) = 0 := by
    have h := congrArg f (show (4 : ZMod 4) = 0 by decide)
    simpa only [map_ofNat, map_zero] using h
  have htwo : (2 : K) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rwa [show (2 : K) ^ 2 = 4 by norm_num]
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 htwo
  exact ⟨ZMod.castHom (dvd_refl 2) K, Subsingleton.elim _ _⟩

private theorem fiberToSpecResidueField_isPullback {C X : Scheme}
    {c : C ⟶ Spec (.of (ZMod 2))} {f : X ⟶ Spec (.of (ZMod 4))} {u : C ⟶ X}
    {red : ZMod 4 →+* ZMod 2} (hbase : IsPullback u c f (Spec.map (CommRingCat.ofHom red)))
    (y : Spec (.of (ZMod 4))) :
    ∃ (v : Spec ((Spec (.of (ZMod 4))).residueField y) ⟶ Spec (.of (ZMod 2)))
      (w : f.fiber y ⟶ C), IsPullback w (f.fiberToSpecResidueField y) c v := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((Spec (.of (ZMod 4))).fromSpecResidueField y)
  obtain ⟨g, hg⟩ := zmod_four_ringHom_factor red φ.hom
  let v := Spec.map (CommRingCat.ofHom g)
  have hfactor : v ≫ Spec.map (CommRingCat.ofHom red) =
      (Spec (.of (ZMod 4))).fromSpecResidueField y := by
    dsimp [v]
    rw [← hφ, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext hg
  have hw : f.fiberι y ≫ f = (f.fiberToSpecResidueField y ≫ v) ≫
      Spec.map (CommRingCat.ofHom red) := by
    rw [Category.assoc, hfactor, f.fiber_fac]
  let w := hbase.lift (f.fiberι y) (f.fiberToSpecResidueField y ≫ v) hw
  refine ⟨v, w, IsPullback.of_right ?_ (hbase.lift_snd _ _ _) hbase⟩
  rw [hbase.lift_fst, hfactor]
  exact IsPullback.of_hasPullback f _

/-- Every flat closed embedded lift modulo four of a smooth special fibre is smooth. -/
theorem smooth_zmod_four_of_flat_embedded_lift
    {C X : Scheme} {i : C ⟶ P3 (.of (ZMod 2))} {j : X ⟶ P3 (.of (ZMod 4))}
    {u : C ⟶ X} {red : ZMod 4 →+* ZMod 2}
    (hi : Smooth (i ≫ structureMap (.of (ZMod 2))))
    (hj : IsClosedImmersion j) (hf : Flat (j ≫ structureMap (.of (ZMod 4))))
    (hcart : IsPullback u i j (ambientMap (CommRingCat.ofHom red))) :
    Smooth (j ≫ structureMap (.of (ZMod 4))) := by
  let := hj
  let := hf
  let := smooth_structureMap (CommRingCat.of (ZMod 4))
  let f := j ≫ structureMap (.of (ZMod 4))
  let c := i ≫ structureMap (.of (ZMod 2))
  have hbase : IsPullback u c f (Spec.map (CommRingCat.ofHom red)) :=
    hcart.paste_vert (ambientMap_cartesian (CommRingCat.ofHom red))
  apply Smooth.of_smooth_fiberToSpecResidueField f
  intro y
  obtain ⟨v, w, hpb⟩ := fiberToSpecResidueField_isPullback hbase y
  exact MorphismProperty.of_isPullback hpb hi

/-- The relative dimension of a smooth special fibre is preserved by a flat embedded lift
modulo four. -/
theorem smoothOfRelativeDimension_zmod_four_of_flat_embedded_lift
    {n : ℕ} {C X : Scheme} {i : C ⟶ P3 (.of (ZMod 2))} {j : X ⟶ P3 (.of (ZMod 4))}
    {u : C ⟶ X} {red : ZMod 4 →+* ZMod 2}
    (hi : SmoothOfRelativeDimension n (i ≫ structureMap (.of (ZMod 2))))
    (hj : IsClosedImmersion j) (hf : Flat (j ≫ structureMap (.of (ZMod 4))))
    (hcart : IsPullback u i j (ambientMap (CommRingCat.ofHom red))) :
    SmoothOfRelativeDimension n (j ≫ structureMap (.of (ZMod 4))) := by
  let c := i ≫ structureMap (.of (ZMod 2))
  let f := j ≫ structureMap (.of (ZMod 4))
  let : SmoothOfRelativeDimension n c := hi
  let : Smooth f := smooth_zmod_four_of_flat_embedded_lift
    (SmoothOfRelativeDimension.smooth n c) hj hf hcart
  have hbase : IsPullback u c f (Spec.map (CommRingCat.ofHom red)) :=
    hcart.paste_vert (ambientMap_cartesian (CommRingCat.ofHom red))
  refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f n fun x => ?_
  obtain ⟨v, w, hpb⟩ := fiberToSpecResidueField_isPullback hbase (f x)
  let g := f.fiberToSpecResidueField (f x)
  let : SmoothOfRelativeDimension n g := MorphismProperty.of_isPullback hpb hi
  have hdim := fiberDimensionAt_eq_of_smoothOfRelativeDimension g n (f.asFiber x)
  have hs : IsPullback (f.fiberι (f x)) g f ((Spec (.of (ZMod 4))).fromSpecResidueField (f x)) :=
    IsPullback.of_hasPullback _ _
  have ht := (topologicalKrullDimAt_fiber_eq_of_isPullback hs (f.asFiber x)).symm.trans hdim
  let dimAt (t : X) := topologicalKrullDimAt (f.fiber (f t)) (f.asFiber t)
  change dimAt (f.fiberι (f x) (f.asFiber x)) = (n : WithBot ℕ∞) at ht
  rwa [f.fiberι_asFiber] at ht

/-- A flat closed embedded lift modulo four of a smooth special fibre is a smooth lift. -/
theorem HasFlatEmbeddedLift.hasSmoothEmbeddedLift_zmod_four
    {C : Scheme} {i : C ⟶ P3 (.of (ZMod 2))} {red : ZMod 4 →+* ZMod 2}
    (h : HasFlatEmbeddedLift i (CommRingCat.ofHom red))
    (hi : Smooth (i ≫ structureMap (.of (ZMod 2)))) :
    HasSmoothEmbeddedLift i (CommRingCat.ofHom red) := by
  obtain ⟨X, j, u, hj, hf, hcart⟩ := h
  exact ⟨X, j, u, hj, smooth_zmod_four_of_flat_embedded_lift hi hj hf hcart, hcart⟩

/-- A flat embedded lift modulo four admits a smooth witness of the same relative dimension. -/
theorem HasFlatEmbeddedLift.exists_smoothOfRelativeDimension_zmod_four
    {n : ℕ} {C : Scheme} {i : C ⟶ P3 (.of (ZMod 2))} {red : ZMod 4 →+* ZMod 2}
    (h : HasFlatEmbeddedLift i (CommRingCat.ofHom red))
    (hi : SmoothOfRelativeDimension n (i ≫ structureMap (.of (ZMod 2)))) :
    ∃ (X : Scheme) (j : X ⟶ P3 (.of (ZMod 4))) (u : C ⟶ X),
      IsClosedImmersion j ∧ SmoothOfRelativeDimension n (j ≫ structureMap (.of (ZMod 4))) ∧
        IsPullback u i j (ambientMap (CommRingCat.ofHom red)) := by
  obtain ⟨X, j, u, hj, hf, hcart⟩ := h
  exact ⟨X, j, u, hj, smoothOfRelativeDimension_zmod_four_of_flat_embedded_lift hi hj hf hcart,
    hcart⟩

#print axioms HasFlatEmbeddedLift.exists_smoothOfRelativeDimension_zmod_four
#print axioms HasFlatEmbeddedLift.hasSmoothEmbeddedLift_zmod_four

end HartshorneC
