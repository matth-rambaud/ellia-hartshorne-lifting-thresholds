module

public import HartshorneC.PinchOddDescentShearEvaluation
public import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpaceOfModule
open Stacks.AlgebraicGeometry.ProjTwistChain Stacks.AlgebraicGeometry.ProjEulerSequence
open HartshorneC.WittCurve

namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k]

abbrev centreVector (j : Fin 2) : shearCenterForms k :=
  ⟨Pi.single (Fin.castAdd 2 j + 2) 1, Submodule.subset_span (Set.mem_range_self j)⟩

abbrev projectionChart (j : Fin 2) : (projectiveSpaceOfModule k (shearCenterForms k)).Opens :=
  Proj.basicOpen _ (SymmetricAlgebra.ι k _ (centreVector k j))

abbrev projectionChartIndex (j : Fin 2) : Fin 4 := Fin.castAdd 2 j + 2

theorem projectionChart_isAffine (j : Fin 2) : IsAffineOpen (projectionChart k j) :=
  Proj.isAffineOpen_basicOpen _ _ (ι_mem_symmetricPower_one k _ _) Nat.one_pos

theorem projection_preimage_chart (j : Fin 2) :
    projection k (Fin 4 → k) (shearCenterForms k) ⁻¹ᵁ projectionChart k j =
      (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι ⁻¹ᵁ
        ((projectiveSpaceOfModuleIsoProjMvPolynomial (coordinateBasis k 3)).hom ⁻¹ᵁ
          wittCoordinateOpen k (projectionChartIndex j)) := by
  unfold projection projectionChart
  rw [mapHom_preimage_basicOpen
    (fun n => SymPow.symmetricPower n k (shearCenterForms k))
    (fun n => SymPow.symmetricPower n k (Fin 4 → k))
    (SymPow.gradedSymAlgMap (shearCenterForms k).subtype)
    (SymmetricAlgebra.ι k _ (centreVector k j)) 1 (ι_mem_symmetricPower_one k _ _) Nat.one_pos]
  congr 1
  change _ = (projectiveSpaceOfModuleIsoProjMvPolynomial (coordinateBasis k 3)).hom ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 4) k) (MvPolynomial.X (projectionChartIndex j))
  rw [projectiveSpaceOfModuleIsoProjMvPolynomial_hom, Proj.map_preimage_basicOpen]
  simp only [SymPow.gradedSymAlgMap_apply, SymPow.symAlgMap_ι]
  congr 1
  change _ = (SymmetricAlgebra.equivMvPolynomial (coordinateBasis k 3)).symm
    (MvPolynomial.X (projectionChartIndex j))
  rw [SymmetricAlgebra.equivMvPolynomial_symm_X]
  congr 1
  funext b
  simp [centreVector, projectionChartIndex, Pi.basisFun_apply]

theorem dual_restrict_center_eq
    (f g : Module.Dual k (Fin 4 → k)) (h₂ : shearCoord k f 2 = shearCoord k g 2)
    (h₃ : shearCoord k f 3 = shearCoord k g 3) :
    f.comp (shearCenterForms k).subtype = g.comp (shearCenterForms k).subtype := by
  have hspan : shearCenterForms k ≤ LinearMap.ker (f - g) := by
    rw [shearCenterForms, Submodule.span_le, Set.range_subset_iff]
    intro a
    fin_cases a
    · exact sub_eq_zero.mpr h₂
    · exact sub_eq_zero.mpr h₃
  ext x
  exact sub_eq_zero.mp (hspan x.property)

theorem projection_point_restrict_center
    (f : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0) (j : Fin 2)
    (hj : shearCoord k f (projectionChartIndex j) = 1)
    (y : (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    (hy : y.val = linearFunctionalPoint k _ f hf) :
    ∃ (hfc : f.comp (shearCenterForms k).subtype ≠ 0),
      projection k _ (shearCenterForms k) y =
        linearFunctionalPoint k _ (f.comp (shearCenterForms k).subtype) hfc := by
  have hfc : f.comp (shearCenterForms k).subtype ≠ 0 := by
    intro he
    have hh := DFunLike.congr_fun he (centreVector k j)
    change shearCoord k f (projectionChartIndex j) = 0 at hh
    rw [hj] at hh
    exact one_ne_zero hh
  refine ⟨hfc, projection_eq_linearFunctionalPoint_of_mem k _ _ y _ hfc
    (LinearMap.ker f) (fun w hw => hw) ?_⟩
  rw [hy, linearSubspace_ker]
  exact Set.mem_singleton _

abbrev projectionCurveMap {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme) :=
  i ≫ projection k (Fin 4 → k) (shearCenterForms k)

abbrev projectionCurvePolyMap {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme) :=
  i ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι ≫
    (projectiveSpaceOfModuleIsoProjMvPolynomial (coordinateBasis k 3)).hom

abbrev projectionCurveOpen {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme) (j : Fin 2) :=
  projectionCurveMap k i ⁻¹ᵁ projectionChart k j

theorem projectionCurveOpen_eq {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme) (j : Fin 2) :
    projectionCurveOpen k i j =
      (projectionCurvePolyMap k i) ⁻¹ᵁ wittCoordinateOpen k (projectionChartIndex j) := by
  simp only [projectionCurveOpen, projectionCurveMap, projectionCurvePolyMap,
    Scheme.Hom.comp_preimage, projection_preimage_chart]

def projectionCurveRatio {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    (j : Fin 2) (l : Fin 4) : Γ(C, projectionCurveOpen k i j) :=
  ((projectionCurvePolyMap k i).appLE _ _ (projectionCurveOpen_eq k i j).le).hom
    (chartFracSection k 3 (projectionChartIndex j) l)

theorem projectionCurveRatio_eval [IsAlgClosed k] {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    (j : Fin 2) (l : Fin 4) (f : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0)
    (hj : shearCoord k f (projectionChartIndex j) = 1)
    (p : Spec (.of k) ⟶ C)
    (hp : p ≫ i ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι =
      pointOfClosedPoint (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
        (linearFunctionalPoint k _ f hf) (linearFunctionalPoint_isClosed k _ f hf)) :
    ∃ hpU : (⊤ : (Spec (.of k)).Opens) ≤ p ⁻¹ᵁ projectionCurveOpen k i j,
      (p.appLE _ _ hpU).hom (projectionCurveRatio k i j l) = shearCoordinateRow f l := by
  let c := shearCoordinateRow f
  have hc : IsUnit (c (projectionChartIndex j)) := by
    change IsUnit ((Scheme.ΓSpecIso (.of k)).inv (shearCoord k f (projectionChartIndex j)))
    rw [hj]
    exact isUnit_one.map (Scheme.ΓSpecIso (.of k)).inv.hom
  let q := projectiveMapOfCoordinateRow (𝟙 (Spec (.of k))) c hc
  have hq : p ≫ projectionCurvePolyMap k i = q := by
    have hh := shearCoordinateRow_point f hf (projectionChartIndex j) hc
    unfold projectionCurvePolyMap
    rw [← Category.assoc i, ← Category.assoc p, hp, ← hh, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  obtain ⟨hqU, hratio⟩ := shearCoordinateRow_ratio f (projectionChartIndex j) l hj
  have hpU : (⊤ : (Spec (.of k)).Opens) ≤ p ⁻¹ᵁ projectionCurveOpen k i j := by
    rw [projectionCurveOpen_eq, ← Scheme.Hom.comp_preimage, hq]
    exact hqU
  refine ⟨hpU, ?_⟩
  unfold projectionCurveRatio
  have hcomp := Scheme.Hom.appLE_comp_appLE p (projectionCurvePolyMap k i)
    (wittCoordinateOpen k (projectionChartIndex j)) (projectionCurveOpen k i j) ⊤
    (projectionCurveOpen_eq k i j).le hpU
  rw [← CommRingCat.comp_apply, hcomp]
  rw [Stacks.TwistPullbackPinned.appLE_congr_hom hq _ _ _ hqU]
  exact hratio

/-- A normalized closed point of the curve gives a rational point of the
actual inverse image of the projection chart, with the expected ratios. -/
theorem exists_projectionCurve_chart_point [IsAlgClosed k] {C : Scheme}
    (i : C ⟶ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).toScheme)
    [IsClosedImmersion (i ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι)]
    (j : Fin 2) (f : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0)
    (hj : shearCoord k f (projectionChartIndex j) = 1)
    (hm : linearFunctionalPoint k _ f hf ∈
      Set.range (i ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι)) :
    ∃ (q : Spec (.of k) ⟶ (projectionCurveOpen k i j).toScheme),
      q ≫ (projectionCurveOpen k i j).ι ≫ i ≫
          (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι =
        pointOfClosedPoint (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
          (linearFunctionalPoint k _ f hf) (linearFunctionalPoint_isClosed k _ f hf) ∧
      ∀ l, (q.appTop).hom ((projectionCurveOpen k i j).topIso.inv.hom
        (projectionCurveRatio k i j l)) = shearCoordinateRow f l := by
  let s := pointOfClosedPoint (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
    (linearFunctionalPoint k _ f hf) (linearFunctionalPoint_isClosed k _ f hf)
  let a := i ≫ (projectionDomain k (Fin 4 → k) (shearCenterForms k)).ι
  have hsub : Set.range s ⊆ Set.range a := by
    rw [Set.range_eq_singleton (pointOfClosedPoint_apply
      (projectiveSpaceOfModuleToSpec k (Fin 4 → k)) _ _), Set.singleton_subset_iff]
    exact hm
  let p := IsClosedImmersion.liftOfReduced a s hsub
  have hp : p ≫ a = s := IsClosedImmersion.liftOfReduced_fac _ _ _
  let U := projectionCurveOpen k i j
  obtain ⟨hpU, -⟩ := projectionCurveRatio_eval k i j 0 f hf hj p hp
  have hpr : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨x, rfl⟩
    exact hpU trivial
  let q := IsOpenImmersion.lift U.ι p hpr
  have hq : q ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  refine ⟨q, by change q ≫ U.ι ≫ a = s; rw [← Category.assoc, hq, hp], ?_⟩
  intro l
  obtain ⟨hpU', he⟩ := projectionCurveRatio_eval k i j l f hf hj p hp
  have hpcomp : (U.topIso.inv ≫ q.appTop) =
      p.appLE U ⊤ hpU' := by
    have hu : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr
    have htop : q.appLE ⊤ ⊤ (show (⊤ : (Spec (.of k)).Opens) ≤ q ⁻¹ᵁ ⊤ from le_top) =
        q.appTop := Scheme.Hom.appLE_eq_app q
    rw [← hu, ← htop, Scheme.Hom.appLE_comp_appLE,
      Stacks.TwistPullbackPinned.appLE_congr_hom hq _ _ _ hpU']
  rw [← CommRingCat.comp_apply, hpcomp]
  exact he

#print axioms exists_projectionCurve_chart_point

end HartshorneC.OddGrid
