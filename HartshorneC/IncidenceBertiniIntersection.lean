module

public import HartshorneC.IncidenceBertiniIntersectionTopology

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k]

theorem LineFrame.UnitMinor.chartCoords_has_frame_coords {A : LineFrame k}
    (P : A.UnitMinor) {Y : Scheme} (g : Y ⟶ polynomialP3 (.of k)) {j : Fin 4}
    (hj : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ coordinateOpen k j)
    (u : Y ⟶ polynomialP1 (.of k)) (hu : u ≫ P.embedding = g) :
    let τ := (g.appLE (coordinateOpen k j) ⊤ hj).hom.comp (sectionsChartEquiv k j).toRingHom
    ∃ a b, (A.map (τ.comp C)).atCoords a b = chartCoords j τ := by
  let U := coordinateOpen k j
  let θ := (g.appLE U ⊤ hj).hom
  have huU : (⊤ : Y.Opens) ≤ u ⁻¹ᵁ (P.embedding ⁻¹ᵁ U) := by
    change (⊤ : Y.Opens) ≤ (u ≫ P.embedding) ⁻¹ᵁ U
    simpa only [hu] using hj
  let η := (u.appLE (P.embedding ⁻¹ᵁ U) ⊤ huU).hom
  have hθ : θ = η.comp (P.embedding.app U).hom := by
    subst g
    exact congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appLE u P.embedding U ⊤ huU)
  dsimp only
  apply P.exists_atCoords_map_of_eval₂_equations
  intro i
  exact eval₂_chartCoords_eq_zero_of_factors P.embedding j θ η hθ
    (P.equation i) (P.equation_mem_projectiveIdeal i)

theorem chartCoords_succAbove {Y : Scheme} (j : Fin 4)
    (τ : MvPolynomial (Fin 3) k →+* Γ(Y, ⊤)) (i : Fin 3) :
    chartCoords j τ (j.succAbove i) = τ (X i) := by
  simp [chartCoords]

/-- Two distinct line embeddings through a common nonzero vector have
scheme-theoretic intersection `Spec k`, with its own structural map as
the isomorphism. -/
theorem LineFrame.UnitMinor.lineIntersection_isIso {A B : LineFrame k}
    (P : A.UnitMinor) (Q : B.UnitMinor) (hA : A.independent)
    {w : Fin 4 → k} (hw : w ≠ 0) (hwA : w ∈ A.frameSpan) (hwB : w ∈ B.frameSpan)
    (hBA : ¬ B.frameSpan ≤ A.frameSpan) :
    IsIso ((pullback.fst P.embedding Q.embedding ≫ P.embedding) ≫ projModelToSpec k 3) := by
  let Y := pullback P.embedding Q.embedding
  let u := pullback.fst P.embedding Q.embedding
  let v := pullback.snd P.embedding Q.embedding
  let g : Y ⟶ polynomialP3 (.of k) := u ≫ P.embedding
  have hg : v ≫ Q.embedding = g := pullback.condition.symm
  have : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (u ≫ P.embedding))
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  let U := projectiveCoordinateChart k j
  have hjU : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ U.val := by
    intro x _
    have h₁ : g x ∈ Set.range P.embedding := ⟨u x, rfl⟩
    have h₂ : g x ∈ Set.range Q.embedding := ⟨v x, by rw [← Scheme.Hom.comp_apply, hg]⟩
    exact P.mem_coordinateOpen_of_common_point Q hA hj hwA hwB hBA h₁ h₂
  have hU : g ⁻¹ᵁ U.val = ⊤ := top_unique hjU
  have hAff : IsAffineOpen (⊤ : Y.Opens) := hU ▸ U.property.preimage g
  have : IsAffine (⊤ : Y.Opens) := hAff
  have : IsAffine Y := .of_isIso Y.topIso.inv
  let τ : MvPolynomial (Fin 3) k →+* Γ(Y, ⊤) :=
    (g.appLE U.val ⊤ hjU).hom.comp (sectionsChartEquiv k j).toRingHom
  have hsurj : Function.Surjective τ := by
    have hres : IsIso (Y.presheaf.map (homOfLE hjU).op) := by
      rw [show homOfLE hjU = eqToHom hU.symm from Subsingleton.elim _ _]
      infer_instance
    exact ((ConcreteCategory.bijective_of_isIso (Y.presheaf.map (homOfLE hjU).op)).surjective.comp
      (g.app_surjective U.val U.property)).comp (sectionsChartEquiv k j).surjective
  let f : k →+* Γ(Y, ⊤) := τ.comp C
  have hL := P.chartCoords_has_frame_coords g hjU u rfl
  have hR := Q.chartCoords_has_frame_coords g hjU v hg
  obtain ⟨a, ha⟩ := LineFrame.common_frameSpan_map_eq_smul hA hw hwA hwB hBA f hL hR
  have ha1 : a * f (w j) = 1 := by
    simpa only [chartCoords_pivot, Pi.smul_apply, smul_eq_mul, Function.comp_apply] using
      (congrFun ha j).symm
  have ha' : a = f ((w j)⁻¹) := by
    apply ((isUnit_iff_ne_zero.mpr hj).map f).mul_left_inj.mp
    rw [ha1, ← map_mul, inv_mul_cancel₀ hj, map_one]
  let e : MvPolynomial (Fin 3) k →+* k := eval fun r => (w j)⁻¹ * w (j.succAbove r)
  have hτ : τ = f.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f r = f (e (C r))
      rw [show e (C r) = r from eval_C _]
    · intro r
      change τ (X r) = f (e (X r))
      rw [← chartCoords_succAbove j τ, ha, ha']
      simp [e]
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨q, hq⟩ := hsurj b
    exact ⟨e q, (DFunLike.congr_fun hτ q).symm.trans hq⟩
  obtain ⟨u', v', huv'⟩ := P.exists_common_rational_point Q hw hwA hwB
  let x : Spec (.of k) ⟶ Y := pullback.lift u' v' huv'
  have : Nontrivial Γ(Y, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).hom.hom.comp x.appTop.hom).domain_nontrivial
  let p := projModelToSpec k 3
  let hp := g ≫ p
  let := sectionsAlgebra hp ⊤
  have hbasef : f = algebraMap k Γ(Y, ⊤) := by
    ext r
    change (g.appLE U.val ⊤ hjU).hom (sectionsChartEquiv k j (C r)) = _
    rw [coordinateOpen_coeff]
    have hcomp : p.appLE ⊤ U.val le_top ≫ g.appLE U.val ⊤ hjU = hp.appTop :=
      (Scheme.Hom.appLE_comp_appLE g p ⊤ U.val ⊤ le_top hjU).trans hp.appLE_eq_app
    change (p.appLE ⊤ U.val le_top ≫ g.appLE U.val ⊤ hjU).hom
      ((Scheme.ΓSpecIso (.of k)).inv.hom r) = _
    rw [hcomp]
    change (hp.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r) =
      (Y.presheaf.map (homOfLE (le_top (a := (⊤ : Y.Opens)))).op).hom (baseScalarMap hp r)
    rw [show homOfLE (le_top (a := (⊤ : Y.Opens))) = 𝟙 _ from Subsingleton.elim _ _]
    simp [baseScalarMap]
  let E := RingEquiv.ofBijective f ⟨f.injective, hf⟩
  have hbase := affineOpen_fromSpec_comp_structure hp ⟨⊤, isAffineOpen_top Y⟩
  change (isAffineOpen_top Y).fromSpec ≫ hp =
    Spec.map (CommRingCat.ofHom (algebraMap k Γ(Y, ⊤))) at hbase
  rw [IsAffineOpen.fromSpec_top, ← hbasef] at hbase
  have : IsIso (Y.isoSpec.inv ≫ hp) := by
    rw [hbase]
    exact inferInstanceAs (IsIso (Spec.map E.toCommRingCatIso.hom))
  exact IsIso.of_isIso_comp_left Y.isoSpec.inv hp

end HartshorneC
