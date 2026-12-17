module

public import HartshorneC.PinchOddDescentProjectionChart
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.AvoidingLinesOfClosedSubset
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.GenericProjection
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.AlgebraicGeometry.CodimensionOneDivisor.Basic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.ProjectiveSpaceOfModule
open Stacks.AlgebraicGeometry.CodimensionOneDivisor (ringKrullDim_stalk_eq_codimension_closureSingleton)

namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false

/-- An embedded curve of dimension at most one in projective three-space
admits a projection from a disjoint line. -/
theorem exists_line_projection_center
    {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hV : Module.finrank k V = 4) {C : Scheme}
    (i : C ⟶ projectiveSpaceOfModule k V) [IsClosedImmersion i]
    (hdim : topologicalKrullDim C ≤ 1) :
    ∃ W : Submodule k V, Module.finrank k W = 2 ∧
      Disjoint (Set.range i) (linearSubspace k V W) := by
  let Y := projectiveSpaceOfModule k V
  let s := projectiveSpaceOfModuleToSpec k V
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have : IrreducibleSpace Y := inferInstanceAs (IrreducibleSpace (projectiveSpaceOfModule k V))
  have hs : IsProper s := inferInstanceAs (IsProper (projectiveSpaceOfModuleToSpec k V))
  have hi : IsProper (i ≫ s) := inferInstance
  have hNC : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (i ≫ s)
  have hCC : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (i ≫ s)
  have hC : IsNoetherian C := ⟨⟩
  have hY : topologicalKrullDim Y = 3 :=
    topologicalKrullDim_projectiveSpaceOfModule_of_finrank_eq (n := 3) hV
  have hR : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  have hne : Set.range i ≠ Set.univ := by
    have hb := topologicalKrullDim_closure_range_le k i (i ≫ s) s rfl
    change topologicalKrullDim (closure (Set.range i)) ≤ topologicalKrullDim C at hb
    intro he
    rw [he, closure_univ, topologicalKrullDim_univ, hY] at hb
    exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 1) (hb.trans hdim)
  obtain ⟨f, hf, hp⟩ := exists_linearFunctionalPoint_notMem_of_ne_univ k V hR hne
  have hcodim (x : Y) (hx : x ∈ Set.range i) :
      (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) := by
    obtain ⟨z, rfl⟩ := hx
    have hcl := (topologicalKrullDim_closure_singleton_image_le k i (i ≫ s) s rfl z).trans
      (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hdim)
    have hs : ringKrullDim (Y.presheaf.stalk (i z)) +
        topologicalKrullDim (closure ({i z} : Set Y)) = topologicalKrullDim Y := by
      rw [topologicalKrullDim_closure_singleton_eq_trdeg k Y s (i z), add_comm,
        topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y s (i z),
        topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y s (i z)]
    rw [hY, ringKrullDim_stalk_eq_codimension_closureSingleton] at hs
    by_contra! hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hn] at hs hlt
    have hlt' : n < 2 := by exact_mod_cast hlt
    have hnl : n ≤ 1 := by omega
    have hsum : (3 : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) + 1 := hs.symm.le.trans
      (add_le_add (by exact_mod_cast hnl) hcl)
    exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 1 + 1) hsum
  obtain ⟨W, hW, -, hdisj⟩ := exists_line_disjoint_of_forall_codimension_ge_two k V
    (by omega : 3 ≤ Module.finrank k V) (Set.range i) hR hcodim
    (linearFunctionalPoint k V f hf) (linearFunctionalPoint_isClosed k V f hf) hp
  have hsum := Submodule.finrank_quotient_add_finrank W
  exact ⟨W, by rw [hW, hV] at hsum; omega, hdisj.symm⟩

/-- The subspace of linear forms defining the standard fixed line of the
shear group. -/
def shearCenterForms (k : Type) [Field k] : Submodule k (Fin 4 → k) :=
  Submodule.span k (Set.range fun j : Fin 2 => Pi.single ((Fin.castAdd 2 j + 2)) 1)

theorem finrank_shearCenterForms (k : Type) [Field k] :
    Module.finrank k (shearCenterForms k) = 2 := by
  let e : Fin 2 → Fin 4 := fun j => Fin.castAdd 2 j + 2
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact ((by decide : (2 : Fin 4) ≠ 3) hab).elim
    · exact ((by decide : (3 : Fin 4) ≠ 2) hab).elim
    · rfl
  change Module.finrank k (Submodule.span k (Set.range fun j => Pi.single (e j) 1)) = 2
  have hi := (Pi.basisFun k (Fin 4)).linearIndependent.comp e he
  have hfun : (⇑(Pi.basisFun k (Fin 4)) ∘ e) = (fun j => Pi.single (e j) 1) := by
    funext a b
    simp only [Function.comp_apply, Pi.basisFun_apply]
  rw [← hfun]
  exact (finrank_span_eq_card hi).trans (Fintype.card_fin 2)

private theorem shearModuleIso_move (k : Type) [Field k]
    (M : Matrix.GeneralLinearGroup (Fin 4) k) :
    (move (.of k) M).hom ≫ (shearModuleIso k).hom =
      (shearModuleIso k).hom ≫ ProjectiveSpaceOfModule.map k (Fin 4 → k)
        (Matrix.GeneralLinearGroup.toLin M)⁻¹ := by
  simp only [move, shearModuleIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [show (projectiveSpaceMatrixToAut k 3 M).asIso.hom =
        (projectiveSpaceLinearToAut (coordinateBasis k 3)
          (Matrix.GeneralLinearGroup.toLin M)).asIso.hom from rfl,
    projectiveSpaceLinearToAut_hom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A projective matrix change of coordinates can place an embedded curve
away from the fixed line of the standard shear group. -/
theorem exists_move_disjoint_shear_center
    (k : Type) [Field k] [IsAlgClosed k] {C : Scheme}
    (i : C ⟶ P3 (.of k)) [IsClosedImmersion i] (hdim : topologicalKrullDim C ≤ 1) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 4) k,
      Disjoint (Set.range (i ≫ (move (.of k) M).hom ≫ (shearModuleIso k).hom))
        (linearSubspace k (Fin 4 → k) (shearCenterForms k)) := by
  let j := i ≫ (shearModuleIso k).hom
  have hj : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (i ≫ (shearModuleIso k).hom))
  obtain ⟨W, hW, hdisj⟩ := exists_line_projection_center
    (by simp : Module.finrank k (Fin 4 → k) = 4) j hdim
  let e : shearCenterForms k ≃ₗ[k] W :=
    LinearEquiv.ofFinrankEq _ _ ((finrank_shearCenterForms k).trans hW.symm)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  let G := LinearMap.GeneralLinearGroup.ofLinearEquiv g
  let M := Matrix.GeneralLinearGroup.toLin.symm G⁻¹
  have hM : (Matrix.GeneralLinearGroup.toLin M)⁻¹ = G := by simp [M]
  refine ⟨M, ?_⟩
  rw [shearModuleIso_move, hM, ← Category.assoc]
  by_contra hn
  let S := Set.range j ∩ (ProjectiveSpaceOfModule.map k (Fin 4 → k) G) ⁻¹'
    linearSubspace k (Fin 4 → k) (shearCenterForms k)
  have hc : IsClosed S := j.isClosedEmbedding.isClosed_range.inter
    ((isClosed_linearSubspace k (Fin 4 → k) _).preimage
      (ProjectiveSpaceOfModule.map k (Fin 4 → k) G).continuous)
  have hne : S.Nonempty := by
    obtain ⟨p, ⟨z, rfl⟩, hp⟩ := Set.not_disjoint_iff.mp hn
    exact ⟨j z, ⟨z, rfl⟩, hp⟩
  have : IsLocallyNoetherian (projectiveSpaceOfModule k (Fin 4 → k)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints_of_isClosed _ hne hc
  obtain ⟨f, hf, rfl⟩ := exists_eq_linearFunctionalPoint k _ y (mem_closedPoints_iff.mp hyc)
  have hfG : (G : (Fin 4 → k) →ₗ[k] (Fin 4 → k)).dualMap f ≠ 0 := by
    intro hh
    apply hf
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := g.surjective z
    exact DFunLike.congr_fun hh w
  have hs : linearFunctionalPoint k _ ((G : (Fin 4 → k) →ₗ[k] _).dualMap f) hfG ∈
      linearSubspace k _ (shearCenterForms k) := by
    rw [← map_linearFunctionalPoint k _ G f hf hfG]
    exact hy.2
  have hs' := (mem_linearSubspace_iff k _ _ _).mp hs
  have hfw : linearFunctionalPoint k _ f hf ∈ linearSubspace k _ W := by
    apply (mem_linearSubspace_iff k _ _ _).mpr
    intro w hw
    obtain ⟨v, hv⟩ := e.surjective ⟨w, hw⟩
    have hvz := hs' v.property
    rw [mem_pointSubmodule_iff, linearFunctionalPoint_ι_mem] at hvz ⊢
    change f (g v) = 0 at hvz
    rw [← hg v, hv] at hvz
    exact hvz
  exact Set.disjoint_left.mp hdisj hy.1 hfw

#print axioms exists_line_projection_center
#print axioms exists_move_disjoint_shear_center

end HartshorneC.OddGrid
