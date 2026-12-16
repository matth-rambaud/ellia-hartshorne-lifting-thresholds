module

public import HartshorneC.PinchGlueTrunc
public import HartshorneC.PinchLineSpecialUnionBaseChange
public import HartshorneC.RatioCharts

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Divisors Stacks.ProjectiveCohomology HartshorneC.Ratios

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- At the final precision of the ratio calculation, both families of
local equations agree up to units on the shorter truncation. Gluing them
recovers the marked projective lines over that truncation. -/
theorem Configuration.markedLines_of_ratioStage
    {R k K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k] [Field K]
    {p d : ℕ} {ι : ZMod p →+* k} (D : Configuration ι) (η : k →+* K)
    {π : R} (hπ : Irreducible π) (e : ℕ)
    (red : R →+* K) (hred : Function.Surjective red) (hπ₀ : red π = 0)
    (b : grading (Trunc π (2*e+1)) d) [Flat (surfaceMap b)]
    {S : Scheme} (i₀ : S ⟶ polynomialP3 (.of K)) {g : S ⟶ projectiveHypersurface b}
    [IsClosedImmersion g]
    (hg : IsPullback g i₀ (projectiveHypersurfaceι b)
      (modRed (truncRed red hπ₀ (Nat.succ_pos (2*e)))))
    {J : Type} (V : J → (projectiveHypersurface b).Opens) (hV : ∀ i, IsAffineOpen (V i))
    (H : Atlas g V e) (P : Stage H (e+1))
    (ht : ∀ W, H.t W = truncChartParameter (surfaceMap b) W)
    (A B : S.IdealSheafData)
    (hA : IsEffectiveCartierDivisor A) (hB : IsEffectiveCartierDivisor B)
    (left : LineComponents i₀ A (D.leftUnitMinor η))
    (right : LineComponents i₀ B (D.rightUnitMinor η))
    (hx : ∀ i, A.ideal (chartPreimage g ⟨V i, hV i⟩) = Ideal.span {H.x₀ i})
    (hy : ∀ i, B.ideal (chartPreimage g ⟨V i, hV i⟩) = Ideal.span {H.y₀ i}) :
    Nonempty (D.MarkedLines η (truncRed red hπ₀ (Nat.succ_pos e))) := by
  let U : J → (projectiveHypersurface b).affineOpens := fun i => ⟨V i, hV i⟩
  have hcover (z : projectiveHypersurface b) : ∃ i, z ∈ (U i).val := by
    obtain ⟨x, rfl⟩ :=
      (isHomeomorph_projectiveSpecialFibre_trunc hπ (Nat.succ_pos (2*e)) hred hπ₀ hg).surjective z
    have hm : x ∈ ⨆ i, part g V i := H.cover (Opens.mem_top x)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hm
    exact ⟨i, hi⟩
  let hm : 0 < e + 1 := Nat.succ_pos e
  let hmn : e + 1 ≤ 2*e + 1 := by omega
  let step := truncToTrunc π hmn
  let b' := GradedRingHom.gradedAddHom (polyRed step) d b
  let rs := truncRed red hπ₀ hm
  let rl := truncRed red hπ₀ (Nat.succ_pos (2*e))
  obtain ⟨v, hv⟩ := projectiveHypersurface_pullback step b
  have hvs : IsPullback v (surfaceMap b') (surfaceMap b) (Spec.map (CommRingCat.ofHom step)) :=
    hv.flip.paste_vert (isPullback_projModelToSpec _ _ 3 step).flip
  have hgs := hg.paste_vert (isPullback_projModelToSpec _ _ 3 rl).flip
  have : LocallyOfFiniteType (surfaceMap b) := by unfold surfaceMap; infer_instance
  have : LocallyOfFinitePresentation (surfaceMap b) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hxl (i j : J) : ∃ c : Γ(projectiveHypersurface b, (U i).val ⊓ (U j).val),
      IsUnit c ∧ truncChartParameter (surfaceMap b) ((U i).val ⊓ (U j).val) ^ (e+1) ∣
        c * chartRestrict inf_le_left (P.x i) - chartRestrict inf_le_right (P.x j) := by
    refine ⟨P.v i j * H.e i j, (P.change i j).unit.mul (H.e_unit i j), P.a i j, ?_⟩
    change P.v i j * H.e i j * restrict inf_le_left (P.x i) - restrict inf_le_right (P.x j) =
      truncChartParameter (surfaceMap b) (V i ⊓ V j) ^ (e+1) * P.a i j
    rw [(P.change i j).fst, ht]
    ring
  have hyr (i j : J) : ∃ c : Γ(projectiveHypersurface b, (U i).val ⊓ (U j).val),
      IsUnit c ∧ truncChartParameter (surfaceMap b) ((U i).val ⊓ (U j).val) ^ (e+1) ∣
        c * chartRestrict inf_le_left (P.y i) - chartRestrict inf_le_right (P.y j) := by
    refine ⟨P.v i j, (P.change i j).unit, P.b i j, ?_⟩
    change P.v i j * restrict inf_le_left (P.y i) - restrict inf_le_right (P.y j) =
      truncChartParameter (surfaceMap b) (V i ⊓ V j) ^ (e+1) * P.b i j
    rw [(P.change i j).snd, ht]
    ring
  obtain ⟨u, I, hu, hug, hI, hIA⟩ :=
    exists_truncRelativeCartier_of_principal_charts hπ hmn hm red hred hπ₀ hvs hgs
      U hcover P.x hxl A hA (fun i => (hx i).trans (congrArg (fun t => Ideal.span {t}) (P.hx i).symm))
  obtain ⟨u', I', _hu', hug', hI', hIB⟩ :=
    exists_truncRelativeCartier_of_principal_charts hπ hmn hm red hred hπ₀ hvs hgs
      U hcover P.y hyr B hB (fun i => (hy i).trans (congrArg (fun t => Ideal.span {t}) (P.hy i).symm))
  have hs : IsClosedImmersion (Spec.map (CommRingCat.ofHom step)) :=
    IsClosedImmersion.spec_of_surjective _ (truncToTrunc_surjective π hmn)
  have : IsClosedImmersion v := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hvs.flip hs
  have he : u' = u := (cancel_mono v).mp (hug'.trans hug.symm)
  subst u'
  let i' := projectiveHypersurfaceι b'
  have : IsClosedImmersion (modRed step) := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) (isPullback_projModelToSpec _ _ 3 step) hs
  have hred_comp : modRed rs ≫ modRed step = modRed rl :=
    (projModelMap_comp _ _ _ 3 step rs).trans (congrArg (projModelMap 3)
      (truncRed_comp_truncToTrunc red hπ₀ hmn hm))
  have hcomm : u ≫ i' = i₀ ≫ modRed rs := by
    apply (cancel_mono (modRed step)).mp
    rw [Category.assoc, hv.w, ← Category.assoc, hug, Category.assoc, hred_comp, hg.w]
  have hwhole : IsPullback (u ≫ v) i₀ (projectiveHypersurfaceι b) (modRed rs ≫ modRed step) := by
    rwa [hug, hred_comp]
  have hshort : IsPullback u i₀ i' (modRed rs) := hwhole.of_right hcomm hv.flip
  exact D.markedLines_of_relative_divisors η hπ hm hred hπ₀ i' i₀ u hshort
    A B left right I I' hI hI' hIA hIB

#print axioms Configuration.markedLines_of_ratioStage

end HartshorneC
