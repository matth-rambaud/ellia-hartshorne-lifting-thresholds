module

public import HartshorneC.IncidenceAbelUniqueness
public import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.IdealSheafGlue
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcSheaf

/-!
# Gluing flat closed lifts

Closed subschemes that agree on pairwise overlaps glue. Their flatness over a base and their
identification with a prescribed closed subscheme after base change can be checked on the cover.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.IncidenceAbel

universe u

/-- Glue compatible closed subschemes over an open cover and recover their flatness and
specialization globally. -/
theorem exists_flat_ideal_lift_of_openCover {S Y Y₀ : Scheme.{u}} (f : Y ⟶ S)
    (r : Y₀ ⟶ Y) (D₀ : Y₀.IdealSheafData) (𝒰 : Y.OpenCover)
    (D : ∀ i, (𝒰.X i).IdealSheafData)
    {W : 𝒰.I₀ → 𝒰.I₀ → Scheme.{u}} (a : ∀ i j, W i j ⟶ 𝒰.X i)
    (b : ∀ i j, W i j ⟶ 𝒰.X j)
    (hsq : ∀ i j, IsPullback (a i j) (b i j) (𝒰.f i) (𝒰.f j))
    (hcompat : ∀ i j, (D i).comap (a i j) = (D j).comap (b i j))
    (hFlat : ∀ i, Flat ((D i).subschemeι ≫ 𝒰.f i ≫ f))
    {Y₀U : 𝒰.I₀ → Scheme.{u}} (q₀ : ∀ i, Y₀U i ⟶ Y₀)
    (rU : ∀ i, Y₀U i ⟶ 𝒰.X i)
    (hsq₀ : ∀ i, IsPullback (q₀ i) (rU i) r (𝒰.f i))
    (hred : ∀ i, (D i).comap (rU i) = D₀.comap (q₀ i)) :
    ∃ I : Y.IdealSheafData, I.comap r = D₀ ∧ Flat (I.subschemeι ≫ f) := by
  have : ∀ i, IsOpenImmersion (𝒰.f i) := inferInstance
  have hcov (y : Y) : ∃ i, y ∈ (𝒰.f i).opensRange := by
    obtain ⟨i, v, rfl⟩ := 𝒰.exists_eq y
    exact ⟨i, v, rfl⟩
  have hloc (i j : 𝒰.I₀) (V : Y.affineOpens) (hi : V.val ≤ (𝒰.f i).opensRange)
      (hj : V.val ≤ (𝒰.f j).opensRange) :
      Scheme.IdealSheafData.localIdeal (𝒰.f i) (D i) V hi =
        Scheme.IdealSheafData.localIdeal (𝒰.f j) (D j) V hj := by
    have : IsOpenImmersion (a i j) := MorphismProperty.of_isPullback (hsq i j).flip inferInstance
    have : IsOpenImmersion (b i j) := MorphismProperty.of_isPullback (hsq i j) inferInstance
    refine Scheme.IdealSheafData.localIdeal_eq_of_comap_eq (𝒰.f i) (𝒰.f j)
      (a i j) (b i j) (hsq i j).w ?_ _ _ (hcompat i j) V hi hj
    rintro y ⟨vi, rfl⟩ ⟨vj, hj⟩
    obtain ⟨z, hz⟩ := Stacks.Hilbert.exists_preimage_of_isPullback (hsq i j) vi vj hj.symm
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩
  let I := Scheme.IdealSheafData.glue 𝒰.f D hloc hcov
  have hI : ∀ i, I.comap (𝒰.f i) = D i := Scheme.IdealSheafData.comap_glue 𝒰.f D hloc hcov
  refine ⟨I, ?_, ?_⟩
  · apply Stacks.Hilbert.idealSheafData_eq_of_comap_eq q₀
      (fun i => MorphismProperty.of_isPullback (hsq₀ i).flip (inferInstance : Flat (𝒰.f i)))
    · intro y
      obtain ⟨i, v, hv⟩ := 𝒰.exists_eq (r y)
      obtain ⟨z, hz⟩ := Stacks.Hilbert.exists_preimage_of_isPullback (hsq₀ i) y v hv.symm
      exact ⟨i, z, hz⟩
    · intro i
      rw [← Scheme.IdealSheafData.comap_comp, (hsq₀ i).w,
        Scheme.IdealSheafData.comap_comp, hI i]
      exact hred i
  · let q (i : 𝒰.I₀) : (I.comap (𝒰.f i)).subscheme ⟶ I.subscheme :=
      (I.comapIso (𝒰.f i)).hom ≫ pullback.snd _ _
    have hq (i : 𝒰.I₀) : IsPullback (q i) (I.comap (𝒰.f i)).subschemeι
        I.subschemeι (𝒰.f i) := by
      refine IsPullback.of_iso_pullback ⟨?_⟩
        ((I.comapIso (𝒰.f i)) ≪≫ pullbackSymmetry _ _) ?_ ?_
      · simp only [q, ← I.comapIso_hom_fst (𝒰.f i), Category.assoc, pullback.condition]
      · simp [q]
      · simp
    have (i : 𝒰.I₀) : IsOpenImmersion (q i) :=
      MorphismProperty.of_isPullback (hq i).flip inferInstance
    let 𝒱 : I.subscheme.OpenCover := Scheme.Cover.mkOfCovers 𝒰.I₀
      (fun i => (I.comap (𝒰.f i)).subscheme) q (fun z => by
        obtain ⟨i, v, hv⟩ := 𝒰.exists_eq (I.subschemeι z)
        obtain ⟨w, hw⟩ := Stacks.Hilbert.exists_preimage_of_isPullback (hq i) z v hv.symm
        exact ⟨i, w, hw⟩)
    have : IsZariskiLocalAtSource @Flat :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
    apply IsZariskiLocalAtSource.of_openCover (P := @Flat) 𝒱
    refine fun i => ?_
    change Flat (q i ≫ I.subschemeι ≫ f)
    rw [← Category.assoc, (hq i).w, Category.assoc, hI i]
    exact hFlat i

#print axioms exists_flat_ideal_lift_of_openCover

end HartshorneC.IncidenceAbel
