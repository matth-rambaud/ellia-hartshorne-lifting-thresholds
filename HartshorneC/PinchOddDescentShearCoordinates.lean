module

public import HartshorneC.PinchOddDescentShearChart
public import HartshorneC.OddShearMatrix
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.FiniteProjection
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.ProjectiveLinearGroup
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingFamilyProportional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpaceOfModule
open scoped Matrix

namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k]

abbrev shearForm (x : Fin 4 → k) :=
  Matrix.GeneralLinearGroup.toLin (shearGL x)⁻¹

abbrev shearModuleIso : P3 (.of k) ≅ projectiveSpaceOfModule k (Fin 4 → k) :=
  spaceIso (.of k) ≪≫ (projectiveSpaceOfModuleIso (coordinateBasis k 3)).symm

/-- On the projective spectrum the shear acts on linear forms by the
inverse matrix, as required by contravariance. -/
theorem shearModuleIso_action (x : Fin 4 → k) (p : P3 (.of k)) :
    (shearModuleIso k).hom (shearAction x p) =
      ProjectiveSpaceOfModule.map k (Fin 4 → k) (shearForm k x) ((shearModuleIso k).hom p) := by
  have he : (move (.of k) (shearGL x)).hom ≫ (shearModuleIso k).hom =
      (shearModuleIso k).hom ≫ ProjectiveSpaceOfModule.map k (Fin 4 → k) (shearForm k x) := by
    simp only [move, shearModuleIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [show (projectiveSpaceMatrixToAut k 3 (shearGL x)).asIso.hom =
        (projectiveSpaceLinearToAut (coordinateBasis k 3)
          (Matrix.GeneralLinearGroup.toLin (shearGL x))).asIso.hom from rfl,
      projectiveSpaceLinearToAut_hom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← map_inv]
  exact congrArg (fun h : P3 (.of k) ⟶ projectiveSpaceOfModule k (Fin 4 → k) => h p) he

private theorem toLin_shearGL_inv (x : Fin 4 → k) (v : Fin 4 → k) :
    (shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) v =
      (block (-x)) *ᵥ v := rfl

/-- Coefficients of a functional along the four standard linear forms. -/
abbrev shearCoord (f : Module.Dual k (Fin 4 → k)) (j : Fin 4) :=
  f (Pi.single j 1)

/-- The two preserved coordinates are the last two. The inverse action
subtracts the two linear forms in those coordinates from the first two. -/
theorem shear_dual_coordinates (x : Fin 4 → k) (f : Module.Dual k (Fin 4 → k)) :
    let g := f.comp (shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k))
    shearCoord k g 0 = shearCoord k f 0 - (x 0 * shearCoord k f 2 + x 2 * shearCoord k f 3) ∧
    shearCoord k g 1 = shearCoord k f 1 - (x 1 * shearCoord k f 2 + x 3 * shearCoord k f 3) ∧
    shearCoord k g 2 = shearCoord k f 2 ∧ shearCoord k g 3 = shearCoord k f 3 := by
  let e (i : Fin 4) : Fin 4 → k := Pi.single i 1
  have h₀ : (block (-x)) *ᵥ e 0 = e 0 - (x 0 • e 2 + x 2 • e 3) := by
    ext i
    fin_cases i <;> simp [e, block, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h₁ : (block (-x)) *ᵥ e 1 = e 1 - (x 1 • e 2 + x 3 • e 3) := by
    ext i
    fin_cases i <;> simp [e, block, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h₂ : (block (-x)) *ᵥ e 2 = e 2 := by
    ext i
    fin_cases i <;> simp [e, block, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h₃ : (block (-x)) *ᵥ e 3 = e 3 := by
    ext i
    fin_cases i <;> simp [e, block, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  change f ((shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) (e 0)) = _ ∧
    f ((shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) (e 1)) = _ ∧
    f ((shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) (e 2)) = _ ∧
    f ((shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) (e 3)) = _
  simp only [toLin_shearGL_inv, h₀, h₁, h₂, h₃, map_sub, map_add, map_smul,
    smul_eq_mul, e, shearCoord, and_self]

/-- A collision on the chart where the third coordinate is one forces
the common projection coordinate and the two shear equations. -/
theorem shear_collision_coord_two (x : Fin 4 → k)
    (f g : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0) (hg : g ≠ 0)
    (hf₂ : shearCoord k f 2 = 1) (hg₂ : shearCoord k g 2 = 1)
    (h : linearFunctionalPoint k _ f hf = ProjectiveSpaceOfModule.map k _
      (shearForm k x) (linearFunctionalPoint k _ g hg)) :
    shearCoord k f 3 = shearCoord k g 3 ∧
    x 0 + shearCoord k g 3 * x 2 = shearCoord k g 0 - shearCoord k f 0 ∧
    x 1 + shearCoord k g 3 * x 3 = shearCoord k g 1 - shearCoord k f 1 := by
  let d := g.comp (shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k))
  obtain ⟨h₀, h₁, h₂, h₃⟩ := shear_dual_coordinates k x g
  have hd₂ : shearCoord k d 2 = 1 := h₂.trans hg₂
  have hd : d ≠ 0 := by
    intro he
    have hh := DFunLike.congr_fun he (Pi.single (2 : Fin 4) 1)
    change shearCoord k d 2 = 0 at hh
    rw [hd₂] at hh
    exact one_ne_zero hh
  have hfd : linearFunctionalPoint k _ f hf = linearFunctionalPoint k _ d hd := by
    rw [h]
    exact map_linearFunctionalPoint k _ (shearForm k x) g hg hd
  have he (j : Fin 4) : shearCoord k f j = shearCoord k d j := by
    have hh := minors_eq_of_linearFunctionalPoint_eq k _ hf hd hfd
      (Pi.single j 1) (Pi.single (2 : Fin 4) 1)
    change shearCoord k f j * shearCoord k d 2 = shearCoord k f 2 * shearCoord k d j at hh
    simpa only [hf₂, hd₂, mul_one, one_mul] using hh
  have he₀ := (he 0).trans h₀
  have he₁ := (he 1).trans h₁
  rw [hg₂, mul_one, mul_comm (x 2), ← sub_sub] at he₀
  rw [hg₂, mul_one, mul_comm (x 3), ← sub_sub] at he₁
  exact ⟨(he 3).trans h₃, by linear_combination he₀, by linear_combination he₁⟩

/-- On the other projection chart the roles of the last two coordinates are
reversed. -/
theorem shear_collision_coord_three (x : Fin 4 → k)
    (f g : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0) (hg : g ≠ 0)
    (hf₃ : shearCoord k f 3 = 1) (hg₃ : shearCoord k g 3 = 1)
    (h : linearFunctionalPoint k _ f hf = ProjectiveSpaceOfModule.map k _
      (shearForm k x) (linearFunctionalPoint k _ g hg)) :
    shearCoord k f 2 = shearCoord k g 2 ∧
    x 2 + shearCoord k g 2 * x 0 = shearCoord k g 0 - shearCoord k f 0 ∧
    x 3 + shearCoord k g 2 * x 1 = shearCoord k g 1 - shearCoord k f 1 := by
  let d := g.comp (shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k))
  obtain ⟨h₀, h₁, h₂, h₃⟩ := shear_dual_coordinates k x g
  have hd₃ : shearCoord k d 3 = 1 := h₃.trans hg₃
  have hd : d ≠ 0 := by
    intro he
    have hh := DFunLike.congr_fun he (Pi.single (3 : Fin 4) 1)
    change shearCoord k d 3 = 0 at hh
    rw [hd₃] at hh
    exact one_ne_zero hh
  have hfd : linearFunctionalPoint k _ f hf = linearFunctionalPoint k _ d hd := by
    rw [h]
    exact map_linearFunctionalPoint k _ (shearForm k x) g hg hd
  have he (j : Fin 4) : shearCoord k f j = shearCoord k d j := by
    have hh := minors_eq_of_linearFunctionalPoint_eq k _ hf hd hfd
      (Pi.single j 1) (Pi.single (3 : Fin 4) 1)
    change shearCoord k f j * shearCoord k d 3 = shearCoord k f 3 * shearCoord k d j at hh
    simpa only [hf₃, hd₃, mul_one, one_mul] using hh
  have he₀ := (he 0).trans h₀
  have he₁ := (he 1).trans h₁
  rw [hg₃, mul_one, mul_comm (x 0)] at he₀
  rw [hg₃, mul_one, mul_comm (x 1)] at he₁
  exact ⟨(he 2).trans h₂, by linear_combination he₀, by linear_combination he₁⟩

/-- A collision of closed projective subsets away from the fixed line has
a pair of geometric coordinate representatives normalized in one of the
two projection charts. -/
theorem exists_normalized_shear_collision [IsAlgClosed k]
    (S T : Set (projectiveSpaceOfModule k (Fin 4 → k)))
    (hS : IsClosed S) (hT : IsClosed T)
    (havoid : ∀ (g : Module.Dual k (Fin 4 → k)) (hg : g ≠ 0),
      linearFunctionalPoint k _ g hg ∈ T → shearCoord k g 2 ≠ 0 ∨ shearCoord k g 3 ≠ 0)
    (x : Fin 4 → k)
    (h : ¬ Disjoint S (ProjectiveSpaceOfModule.map k _ (shearForm k x) '' T)) :
    ∃ (f g : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0) (hg : g ≠ 0),
      linearFunctionalPoint k _ f hf ∈ S ∧ linearFunctionalPoint k _ g hg ∈ T ∧
        linearFunctionalPoint k _ f hf = ProjectiveSpaceOfModule.map k _ (shearForm k x)
          (linearFunctionalPoint k _ g hg) ∧
        ((shearCoord k f 2 = 1 ∧ shearCoord k g 2 = 1) ∨
          (shearCoord k f 3 = 1 ∧ shearCoord k g 3 = 1)) := by
  let a := ProjectiveSpaceOfModule.map k _ (shearForm k x)
  let Z := T ∩ a ⁻¹' S
  have hn : Z.Nonempty := by
    obtain ⟨z, hz, hw⟩ := Set.not_disjoint_iff.mp h
    obtain ⟨w, hwT, hwz⟩ := hw
    exact ⟨w, hwT, by change a w ∈ S; rw [hwz]; exact hz⟩
  have hc : IsClosed Z := hT.inter (hS.preimage a.continuous)
  have : IsLocallyNoetherian (projectiveSpaceOfModule k (Fin 4 → k)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints_of_isClosed _ hn hc
  obtain ⟨d, hd, rfl⟩ := exists_eq_linearFunctionalPoint k _ z (mem_closedPoints_iff.mp hzc)
  have hdZ := hz
  have hdt : linearFunctionalPoint k _ d hd ∈ T := hdZ.1
  have hds : a (linearFunctionalPoint k _ d hd) ∈ S := hdZ.2
  have hnormalize (j : Fin 4) (hj : shearCoord k d j ≠ 0)
      (hfix : ∀ g : Module.Dual k (Fin 4 → k),
        shearCoord k (g.comp (shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k))) j =
          shearCoord k g j) :
      ∃ (f g : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0) (hg : g ≠ 0),
        linearFunctionalPoint k _ f hf ∈ S ∧ linearFunctionalPoint k _ g hg ∈ T ∧
          linearFunctionalPoint k _ f hf = a (linearFunctionalPoint k _ g hg) ∧
            (shearCoord k f j = 1 ∧ shearCoord k g j = 1) := by
    let c := (Units.mk0 (shearCoord k d j) hj)⁻¹
    let g : Module.Dual k (Fin 4 → k) := c • d
    let f := g.comp (shearForm k x : (Fin 4 → k) →ₗ[k] (Fin 4 → k))
    have hg₁ : shearCoord k g j = 1 := by
      change (shearCoord k d j)⁻¹ * shearCoord k d j = 1
      exact inv_mul_cancel₀ hj
    have hf₁ : shearCoord k f j = 1 := (hfix g).trans hg₁
    have nonzero (b : Module.Dual k (Fin 4 → k)) (hb : shearCoord k b j = 1) : b ≠ 0 := by
      intro he
      rw [he] at hb
      exact zero_ne_one hb
    have hg := nonzero g hg₁
    have hf := nonzero f hf₁
    have hgd : linearFunctionalPoint k _ g hg = linearFunctionalPoint k _ d hd :=
      linearFunctionalPoint_units_smul k _ c d hd hg
    have hfg : linearFunctionalPoint k _ f hf = a (linearFunctionalPoint k _ g hg) :=
      (map_linearFunctionalPoint k _ (shearForm k x) g hg hf).symm
    exact ⟨f, g, hf, hg, by rwa [hfg, hgd], hgd.symm ▸ hdt, hfg, hf₁, hg₁⟩
  rcases havoid d hd hdt with h₂ | h₃
  · obtain ⟨f, g, hf, hg, hs, ht, he, hj⟩ := hnormalize 2 h₂
      (fun g => (shear_dual_coordinates k x g).2.2.1)
    exact ⟨f, g, hf, hg, hs, ht, he, Or.inl hj⟩
  · obtain ⟨f, g, hf, hg, hs, ht, he, hj⟩ := hnormalize 3 h₃
      (fun g => (shear_dual_coordinates k x g).2.2.2)
    exact ⟨f, g, hf, hg, hs, ht, he, Or.inr hj⟩

#print axioms exists_normalized_shear_collision

end HartshorneC.OddGrid
