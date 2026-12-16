module

public import HartshorneC.PinchOddDescentModel
public import HartshorneC.PinchOddDescentExtension
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace HartshorneC.OddSplit

set_option backward.isDefEq.respectTransparency false

private theorem shearGL_map_field {K k : Type} [Field K] [Field k]
    (f : K →+* k) (x : Fin 4 → K) :
    Matrix.GeneralLinearGroup.map f (OddGrid.shearGL x) =
      OddGrid.shearGL (fun a => f (x a)) := by
  apply Units.ext
  change (OddGrid.block x).map f = OddGrid.block (fun a => f (x a))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OddGrid.block]

private theorem conjugateIso {K k : Type} [Field K] [Field k] (ι : K →+* k)
    {C T : Scheme} {i : C ⟶ P3 (.of K)} {t : T ⟶ P3 (.of k)} {v : T ⟶ C}
    (h : IsPullback v t i (ambientMap (CommRingCat.ofHom ι))) :
    ∃ (e : T ≅ pullback (i ≫ structureMap (.of K)) (Spec.map (CommRingCat.ofHom ι))),
      e.hom ≫ conjugateEmbedding i ι = t := by
  let hc := conjugateEmbedding_cartesian i ι
  refine ⟨h.isoPullback ≪≫ hc.isoPullback.symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]

private theorem baseChange_and_translate_cartesian
    {K L k : Type} [Field K] [Field L] [Field k] (j : K →+* L) (η : L →+* k)
    {C T : Scheme} (i : C ⟶ P3 (.of K)) (t : T ⟶ P3 (.of k)) {v : T ⟶ C}
    (h : IsPullback v t i (ambientMap (CommRingCat.ofHom (η.comp j))))
    (y : Fin 4 → L) (x : Fin 4 → k) (hxy : ∀ a, η (y a) = x a) :
    ∃ (w : T ⟶ pullback i (ambientMap (CommRingCat.ofHom j))),
      IsPullback w (t ≫ (OddGrid.move (.of k) (OddGrid.shearGL x)).hom)
        (extended i (CommRingCat.ofHom j) ≫ (OddGrid.move (.of L) (OddGrid.shearGL y)).hom)
        (ambientMap (CommRingCat.ofHom η)) := by
  let a := ambientMap (CommRingCat.ofHom j)
  let b := ambientMap (CommRingCat.ofHom η)
  have he : b ≫ a = ambientMap (CommRingCat.ofHom (η.comp j)) :=
    (ambientMap_comp (CommRingCat.ofHom j) (CommRingCat.ofHom η)).symm
  have hw : v ≫ i = (t ≫ b) ≫ a := by rw [Category.assoc, he, h.w]
  let w := pullback.lift v (t ≫ b) hw
  have hbase : IsPullback w t (pullback.snd i a) b := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback i a)
    · rw [pullback.lift_fst, he]
      exact h
    · exact pullback.lift_snd v (t ≫ b) hw
  let g := OddGrid.move (.of k) (OddGrid.shearGL x)
  let G := OddGrid.move (.of L) (OddGrid.shearGL y)
  have hg : b ≫ G.hom = g.hom ≫ b := by
    have hh := OddGrid.move_map (CommRingCat.ofHom η) (OddGrid.shearGL y)
    rw [shearGL_map_field] at hh
    change b ≫ G.hom = (OddGrid.move (.of k) (OddGrid.shearGL
      (fun a => η (y a)))).hom ≫ b at hh
    rw [funext hxy] at hh
    exact hh
  have hmove : IsPullback b g.hom G.hom b := IsPullback.of_vert_isIso ⟨hg⟩
  exact ⟨w, hbase.paste_vert hmove⟩

/-- An obstructed geometric curve descends to an integral smooth curve over the
prime field when the bad shear incidences are cut out by nonzero polynomials. -/
theorem exists_primeField_integralCurve_no_zmod_square_of_shear
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    [IsAlgClosed k] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    {T : Scheme} [IsIntegral T] (t : T ⟶ P3 (.of k)) [IsClosedImmersion t]
    [SmoothOfRelativeDimension 1 (t ≫ structureMap (.of k))]
    (hn : ¬ HasFlatEmbeddedLift t (CommRingCat.ofHom (OddLegendre.wittReduction p k)))
    (hbad : ∀ n : ℕ, ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧
      ∀ x, ¬ Disjoint (Set.range t)
        (OddGrid.shearAction x '' ((OddGrid.pointAction (OddGrid.phi p k))^[n] '' Set.range t)) →
          eval x Q = 0) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsIntegral C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
        ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  obtain ⟨K, _, _, _, ι, C, i, v, hcl, hp⟩ := exists_finite_model_closedImmersion (ZMod p) k t
  let r := Module.finrank (ZMod p) K
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have hr : 0 < r := Module.finrank_pos
  obtain ⟨e, he⟩ := conjugateIso ι.toRingHom hp
  have hset : Set.range (conjugateEmbedding i ι.toRingHom) = Set.range t := by
    rw [← he]
    change _ = Set.range (⇑(conjugateEmbedding i ι.toRingHom) ∘ ⇑e.hom)
    exact (e.hom.surjective.range_comp _).symm
  have hper := range_conjugateEmbedding_frobenius_period p K k i ι
  rw [hset] at hper
  obtain ⟨m, x, hm, hd, hx, hobs, hsep⟩ :=
    OddGrid.exists_disjoint_obstructed_translate p k t hn r hr hper (fun a => hbad a.val)
  obtain ⟨L, _, _, _, j, η, y, hcomp, hdeg, hxy⟩ :=
    exists_extension_of_degree_with_coefficients p K k ι (2*m) (by omega)
      (by rw [Nat.mul_comm]; exact dvd_mul_of_dvd_left hd 2) x hx
  let iL := extended i (CommRingCat.ofHom j.toRingHom) ≫
    (OddGrid.move (.of L) (OddGrid.shearGL y)).hom
  let t' := t ≫ (OddGrid.move (.of k) (OddGrid.shearGL x)).hom
  have hcomp' : η.toRingHom.comp j.toRingHom = ι.toRingHom :=
    congrArg AlgHom.toRingHom hcomp
  obtain ⟨w, hw⟩ := baseChange_and_translate_cartesian j.toRingHom η.toRingHom i t
    (hcomp'.symm ▸ hp) y x hxy
  have ht' : SmoothOfRelativeDimension 1 (t' ≫ structureMap (.of k)) := by
    change SmoothOfRelativeDimension 1 ((t ≫ _) ≫ _)
    rw [Category.assoc, OddGrid.move_base]
    infer_instance
  obtain ⟨_, hI, hsm⟩ := finite_model_isIntegral_smoothOfRelativeDimension η.toRingHom iL t' w hw
  have hiL : IsClosedImmersion iL := by
    dsimp [iL, extended]
    infer_instance
  have : Module.Finite (ZMod p) L := Module.Finite.of_finite
  have : Algebra.IsSeparable (ZMod p) L := inferInstance
  have : IsAlgClosure (ZMod p) k := ⟨inferInstance, inferInstance⟩
  have hw' : IsPullback w t' iL (ambientMap (CommRingCat.ofHom η.toRingHom)) := hw
  obtain ⟨eL, heL⟩ := conjugateIso η.toRingHom hw'
  have hsetL : Set.range (conjugateEmbedding iL η.toRingHom) = Set.range t' := by
    rw [← heL]
    change _ = Set.range (⇑(conjugateEmbedding iL η.toRingHom) ∘ ⇑eL.hom)
    exact (eL.hom.surjective.range_comp _).symm
  have hsepL := pairwise_disjoint_conjugates_of_frobenius p L k iL η
    (by
      rw [hsetL, hdeg]
      exact hsep)
  have hnL : ¬ HasFlatEmbeddedLift (conjugateEmbedding iL η.toRingHom)
      (CommRingCat.ofHom (OddLegendre.wittReduction p k)) := by
    intro hl
    have ht := flatEmbeddedLift_comp_sourceIso eL hl
    rw [heL] at ht
    exact hobs ht
  exact ⟨_, _, primeField_integralCurve_no_zmod_square_of_disjoint_conjugates p L k iL η hsepL hnL⟩

#print axioms exists_primeField_integralCurve_no_zmod_square_of_shear

end HartshorneC.OddSplit
