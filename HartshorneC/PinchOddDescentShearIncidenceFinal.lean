module

public import HartshorneC.PinchOddDescentShearChartGeometry
public import HartshorneC.PinchOddDescentAssemble
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
open AlgebraicGeometry.ProjectiveSpaceOfModule
open Stacks.AlgebraicGeometry.ProjTwistChain

namespace HartshorneC.OddGrid

set_option maxHeartbeats 120000

variable (k : Type) [Field k] [IsAlgClosed k]

private def projectedSection {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    (j : Fin 2) (q : Spec (.of k) ⟶ (projectionCurveOpen k i j).toScheme) :=
  q ≫ (projectionCurveOpen k i j).ι ≫ projectionCurveMap k i

private theorem projectedSection_comp {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    (j : Fin 2) (q : Spec (.of k) ⟶ (projectionCurveOpen k i j).toScheme)
    (f : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0)
    (hq : q ≫ (projectionCurveOpen k i j).ι ≫ i ≫
      (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι =
      pointOfClosedPoint (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
        (linearFunctionalPoint k _ f hf) (linearFunctionalPoint_isClosed k _ f hf)) :
    projectedSection k i j q ≫ projectiveSpaceOfModuleToSpec k (shearCenterForms k) = 𝟙 _ := by
  simp only [projectedSection, projectionCurveMap, Category.assoc, projection_comp_toSpec]
  rw [← Category.assoc i, ← Category.assoc (projectionCurveOpen k i j).ι,
    ← Category.assoc q, hq, pointOfClosedPoint_comp]

private theorem projectedSection_point {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    (j : Fin 2) (q : Spec (.of k) ⟶ (projectionCurveOpen k i j).toScheme)
    (f : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0)
    (hj : shearCoord k f (projectionChartIndex j) = 1)
    (hq : q ≫ (projectionCurveOpen k i j).ι ≫ i ≫
      (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι =
      pointOfClosedPoint (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
        (linearFunctionalPoint k _ f hf) (linearFunctionalPoint_isClosed k _ f hf)) :
    ∃ (hfc : f.comp (shearCenterForms k).subtype ≠ 0),
      projectedSection k i j q (IsLocalRing.closedPoint k) =
        linearFunctionalPoint k _ (f.comp (shearCenterForms k).subtype) hfc := by
  let a : (Spec (.of k) : Scheme) := IsLocalRing.closedPoint k
  let y := i ((projectionCurveOpen k i j).ι (q a))
  have hy : y.val = linearFunctionalPoint k _ f hf := by
    have hh := congrArg (fun g : Spec (.of k) ⟶ projectiveSpaceOfModule k (Fin 4 → k) =>
      g a) hq
    change (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι y =
      pointOfClosedPoint (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
        (linearFunctionalPoint k _ f hf) (linearFunctionalPoint_isClosed k _ f hf) a at hh
    rw [pointOfClosedPoint_apply] at hh
    exact hh
  exact projection_point_restrict_center k f hf j hj y hy

private def shearChartParameterOrder : Fin 2 → Equiv.Perm (Fin 4) :=
  fun j => if j = 0 then Equiv.swap 1 2
    else (Equiv.swap 0 2).trans (Equiv.swap 0 3) |>.trans (Equiv.swap 0 1)

private def otherProjectionChartIndex (j : Fin 2) : Fin 4 := if j = 0 then 3 else 2

omit [IsAlgClosed k] in
private theorem shear_normalized_equations (j : Fin 2) (x : Fin 4 → k)
    (f g : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0) (hg : g ≠ 0)
    (he : linearFunctionalPoint k _ f hf = ProjectiveSpaceOfModule.map k _ (shearForm k x)
      (linearFunctionalPoint k _ g hg))
    (hfN : shearCoord k f (projectionChartIndex j) = 1)
    (hgN : shearCoord k g (projectionChartIndex j) = 1) :
    shearCoord k f 2 = shearCoord k g 2 ∧ shearCoord k f 3 = shearCoord k g 3 ∧
      x (shearChartParameterOrder j 0) + shearCoord k g (otherProjectionChartIndex j) *
        x (shearChartParameterOrder j 1) = shearCoord k g 0 - shearCoord k f 0 ∧
      x (shearChartParameterOrder j 2) + shearCoord k g (otherProjectionChartIndex j) *
        x (shearChartParameterOrder j 3) = shearCoord k g 1 - shearCoord k f 1 := by
  fin_cases j
  · obtain ⟨h₃, h₀, h₁⟩ := shear_collision_coord_two k x f g hf hg hfN hgN he
    exact ⟨hfN.trans hgN.symm, h₃, h₀, h₁⟩
  · obtain ⟨h₂, h₀, h₁⟩ := shear_collision_coord_three k x f g hf hg hfN hgN he
    exact ⟨h₂, hfN.trans hgN.symm, h₀, h₁⟩

/-- Polynomial avoidance on one actual affine chart of the common
projection of the two curves. -/
theorem shear_projection_chart_bad_polynomial
    {C T : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    (t : T ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    [IsClosedImmersion (i ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι)]
    [IsClosedImmersion (t ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι)]
    (j : Fin 2) :
    ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧ ∀ x : Fin 4 → k,
      (∃ (f g : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0) (hg : g ≠ 0),
        linearFunctionalPoint k _ f hf ∈
          Set.range (i ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι) ∧
        linearFunctionalPoint k _ g hg ∈
          Set.range (t ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι) ∧
        linearFunctionalPoint k _ f hf = ProjectiveSpaceOfModule.map k _ (shearForm k x)
          (linearFunctionalPoint k _ g hg) ∧
        shearCoord k f (projectionChartIndex j) = 1 ∧ shearCoord k g (projectionChartIndex j) = 1) →
      eval x Q = 0 := by
  let W := shearCenterForms k
  let B : (projectiveSpaceOfModule k W).affineOpens :=
    ⟨projectionChart k j, projectionChart_isAffine k j⟩
  let F := projectionCurveMap k i
  let G := projectionCurveMap k t
  let F₀ := F ∣_ B.val
  let G₀ := G ∣_ B.val
  let P := pullback F₀ G₀
  let u := pullback.fst F₀ G₀
  let v := pullback.snd F₀ G₀
  let s := projectiveSpaceOfModuleToSpec k W
  let p := u ≫ F₀ ≫ B.val.ι ≫ s
  have hF : IsFinite F := isFinite_projection_of_isClosedImmersion _ _ i rfl
  have hG : IsFinite G := isFinite_projection_of_isClosedImmersion _ _ t rfl
  let A := Γ(P, ⊤)
  let : Algebra k A := (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom).toAlgebra
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := k)
    (by change 0 < Module.finrank k (shearCenterForms k); rw [finrank_shearCenterForms]; decide)
  have : LocallyOfFiniteType s := inferInstanceAs
    (LocallyOfFiniteType (projectiveSpaceOfModuleToSpec k W))
  have : IsFinite F₀ := inferInstanceAs (IsFinite (F ∣_ B.val))
  have : IsFinite G₀ := inferInstanceAs (IsFinite (G ∣_ B.val))
  have : IsAffine B.val.toScheme := B.property
  have : IsFinite u := inferInstanceAs (IsFinite (pullback.fst F₀ G₀))
  have : IsAffine P := isAffine_of_isAffineHom (u ≫ F₀)
  have hpft : LocallyOfFiniteType p := inferInstanceAs
    (LocallyOfFiniteType (u ≫ F₀ ≫ B.val.ι ≫ s))
  have hap := HasRingHomProperty.appTop (P := @LocallyOfFiniteType) p hpft
  have hft' : Algebra.FiniteType k A := RingHom.FiniteType.comp hap
    (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  have hQdim : topologicalKrullDim B.val.toScheme ≤ 1 :=
    B.val.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      (topologicalKrullDim_projectiveSpaceOfModule_of_finrank_eq (n := 1)
        (finrank_shearCenterForms k)).le
  have hdP : topologicalKrullDim P ≤ 1 :=
    (Topology.topologicalKrullDim_le_of_continuous_of_specializes_injective
      (u ≫ F₀).base (u ≫ F₀).continuous
        (fun _ _ h he => eq_of_specializes_of_base_eq_of_isIntegralHom (u ≫ F₀) h he)).trans hQdim
  have hdΓ : topologicalKrullDim P = ringKrullDim A :=
    (IsHomeomorph.topologicalKrullDim_eq _ P.isoSpec.hom.homeomorph.isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have hdim : ringKrullDim A ≤ 1 := hdΓ ▸ hdP
  let a (l : Fin 4) : A := u.appTop ((projectionCurveOpen k i j).topIso.inv.hom
    (projectionCurveRatio k i j l))
  let b (l : Fin 4) : A := v.appTop ((projectionCurveOpen k t j).topIso.inv.hom
    (projectionCurveRatio k t j l))
  let U := b (otherProjectionChartIndex j)
  let d₀ := b 0 - a 0
  let d₁ := b 1 - a 1
  obtain ⟨Q, hQ, hvan⟩ := shear_equations_incidence_polynomial k A hdim U d₀ d₁
    (shearChartParameterOrder j)
  refine ⟨Q, hQ, fun x h => hvan x ?_⟩
  obtain ⟨f, g, hf, hg, hfS, hgT, he, hfN, hgN⟩ := h
  obtain ⟨qf, hqf, hef⟩ := exists_projectionCurve_chart_point k i j f hf hfN hfS
  obtain ⟨qg, hqg, heg⟩ := exists_projectionCurve_chart_point k t j g hg hgN hgT
  have hcoords := shear_normalized_equations k j x f g hf hg he hfN hgN
  have hqfP := projectedSection_comp k i j qf f hf hqf
  have hqgP := projectedSection_comp k t j qg g hg hqg
  obtain ⟨hff, hpf⟩ := projectedSection_point k i j qf f hf hfN hqf
  obtain ⟨hgg, hpg⟩ := projectedSection_point k t j qg g hg hgN hqg
  have hbase : projectedSection k i j qf = projectedSection k t j qg := by
    let rf : {r : Spec (.of k) ⟶ projectiveSpaceOfModule k W // r ≫ s = 𝟙 _} :=
      ⟨projectedSection k i j qf, hqfP⟩
    let rg : {r : Spec (.of k) ⟶ projectiveSpaceOfModule k W // r ≫ s = 𝟙 _} :=
      ⟨projectedSection k t j qg, hqgP⟩
    have hr : pointEquivClosedPoint s rf = pointEquivClosedPoint s rg := by
      apply Subtype.ext
      change projectedSection k i j qf (IsLocalRing.closedPoint k) =
        projectedSection k t j qg (IsLocalRing.closedPoint k)
      rw [hpf, hpg]
      exact linearFunctionalPoint_eq_of_eq k W hff hgg
        (dual_restrict_center_eq k f g hcoords.1 hcoords.2.1)
    exact congrArg Subtype.val ((pointEquivClosedPoint s).injective hr)
  have hFchart : F₀ ≫ B.val.ι = (projectionCurveOpen k i j).ι ≫ F :=
    morphismRestrict_ι _ _
  have hGchart : G₀ ≫ B.val.ι = (projectionCurveOpen k t j).ι ≫ G :=
    morphismRestrict_ι _ _
  have hc : qf ≫ F₀ = qg ≫ G₀ := by
    apply (cancel_mono B.val.ι).mp
    rw [Category.assoc, Category.assoc, hFchart, hGchart]
    exact hbase
  let q := pullback.lift qf qg hc
  have hq : q ≫ p = 𝟙 _ := by
    change q ≫ u ≫ F₀ ≫ B.val.ι ≫ s = _
    rw [← Category.assoc q, pullback.lift_fst, ← Category.assoc F₀, hFchart]
    simpa only [F, s, projectedSection, projectionCurveMap, Category.assoc] using hqfP
  let ev : A →ₐ[k] k :=
    { toRingHom := (q.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      commutes' := fun a => by
        change (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) ≫
          q.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom a = a
        rw [Category.assoc, ← Category.assoc p.appTop, ← Scheme.Hom.comp_appTop, hq]
        simp }
  have ha (l : Fin 4) : ev (a l) = shearCoord k f l := by
    change (Scheme.ΓSpecIso (.of k)).hom.hom
      (q.appTop.hom (u.appTop.hom ((projectionCurveOpen k i j).topIso.inv.hom
        (projectionCurveRatio k i j l)))) = _
    rw [← CommRingCat.comp_apply u.appTop q.appTop, ← Scheme.Hom.comp_appTop,
      pullback.lift_fst, hef l, shearCoordinateRow, ← CommRingCat.comp_apply,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hb (l : Fin 4) : ev (b l) = shearCoord k g l := by
    change (Scheme.ΓSpecIso (.of k)).hom.hom
      (q.appTop.hom (v.appTop.hom ((projectionCurveOpen k t j).topIso.inv.hom
        (projectionCurveRatio k t j l)))) = _
    rw [← CommRingCat.comp_apply v.appTop q.appTop, ← Scheme.Hom.comp_appTop,
      pullback.lift_snd, heg l, shearCoordinateRow, ← CommRingCat.comp_apply,
      Iso.inv_hom_id, CommRingCat.id_apply]
  exact ⟨ev, by dsimp [U, d₀]; rw [map_sub, ha, hb, hb]; exact hcoords.2.2.1,
    by dsimp [U, d₁]; rw [map_sub, ha, hb, hb]; exact hcoords.2.2.2⟩

#print axioms shear_projection_chart_bad_polynomial

end HartshorneC.OddGrid
