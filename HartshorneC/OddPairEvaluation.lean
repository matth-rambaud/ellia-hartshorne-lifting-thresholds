module

public import HartshorneC.OddPairMember

/-! Evaluation of a section at a rational point. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini Stacks.LinearSubspace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (D : FamilyDivisors.{0,0}) {P : Scheme}
theorem affine_evalChart [IsAlgClosed D.k] [LocallyOfFiniteType D.toBase]
    (x : D.X) (hx : IsClosed ({x} : Set D.X)) :
    ∃ E : EvalChart D x, IsAffine E.U.toScheme := by
  obtain ⟨C, -, hxC⟩ := D.exists_chart_le ⊤ x trivial
  let y : C.U.toScheme := ⟨x, hxC⟩
  have hy : IsClosed ({y} : Set C.U.toScheme) := by
    have hpre : ({y} : Set C.U.toScheme) = C.U.ι ⁻¹' ({x} : Set D.X) := by
      ext z
      exact ⟨fun hz => by subst z; rfl, fun hz => Subtype.ext hz⟩
    rw [hpre]
    exact hx.preimage C.U.ι.continuous
  let g := C.U.ι ≫ D.toBase
  let : Algebra D.k (C.U.toScheme.residueField y) :=
    ((Scheme.ΓSpecIso (.of D.k)).inv ≫ g.appTop ≫ C.U.toScheme.Γevaluation y).hom.toAlgebra
  have hg : IsIso (C.U.toScheme.fromSpecResidueField y ≫ g) := by
    rw [fromSpecResidueField_comp_eq_Spec_map_algebraMap D.k g y]
    have : IsIso (CommRingCat.ofHom (algebraMap D.k (C.U.toScheme.residueField y))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (bijective_algebraMap_residueField_of_isClosed g y hy)
    infer_instance
  let x₀ := inv (C.U.toScheme.fromSpecResidueField y ≫ g) ≫ C.U.toScheme.fromSpecResidueField y
  have hbase : (x₀ ≫ C.U.ι) ≫ D.toBase = 𝟙 (Spec (.of D.k)) := by
    simp [x₀, g, Category.assoc]
  have hr : Set.range (x₀ ≫ C.U.ι) = {x} := by
    have hs : Function.Surjective ⇑(inv (C.U.toScheme.fromSpecResidueField y ≫ g)) :=
      (Scheme.homeoOfIso (asIso (inv (C.U.toScheme.fromSpecResidueField y ≫ g)))).surjective
    change Set.range (C.U.ι.base ∘ (C.U.toScheme.fromSpecResidueField y).base ∘
      (inv (C.U.toScheme.fromSpecResidueField y ≫ g)).base) = _
    rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ,
      Scheme.range_fromSpecResidueField, Set.image_singleton]
    rfl
  have : IsAffine C.U.toScheme := C.isAffine
  exact ⟨⟨C.U, C.triv, x₀, hbase, hr⟩, C.isAffine⟩

variable {D}
theorem EvalChart.sum_eq {x : D.X} (E : EvalChart D x) (w : D.V) :
    (Scheme.ΓSpecIso (.of D.k)).hom (E.a.appTop (FamilyDivisors.chartFunction E.e w)) =
      ∑ i : D.basisIndex, E.row i * D.basis.repr w i.down := by
  rw [FamilyDivisors.chartFunction_eq_sum, map_sum, map_sum]
  refine Fintype.sum_equiv Equiv.ulift.symm _ _ fun i => ?_
  rw [map_mul, map_mul, mul_comm]
  congr 1
  have h := congrArg Scheme.Hom.appTop E.h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
  exact (congrArg (fun x => (Scheme.ΓSpecIso (.of D.k)).hom x)
    (ConcreteCategory.congr_hom h ((Scheme.ΓSpecIso (.of D.k)).inv (D.basis.repr w i)))).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of D.k)).inv_hom_id _)

theorem EvalChart.mem {x : D.X} (E : EvalChart D x) [IsAffine E.U.toScheme] (w : D.V) :
    x ∈ D.divisorSet w ↔ (∑ i : D.basisIndex, E.row i * D.basis.repr w i.down) = 0 := by
  let q := Classical.arbitrary (Spec (.of D.k))
  have he : E.U.ι (E.a q) = x := Set.mem_singleton_iff.mp
    (E.hr ▸ (show (E.a ≫ E.U.ι) q ∈ Set.range (E.a ≫ E.U.ι) from ⟨q,rfl⟩))
  rw [← E.sum_eq]
  have hm := FamilyDivisors.mem_divisorSet_iff E.e w (E.a q)
  rw [he, Scheme.zeroLocus_singleton] at hm
  rw [hm]
  let s := FamilyDivisors.chartFunction E.e w
  change q ∉ E.a ⁻¹ᵁ E.U.toScheme.basicOpen s ↔ _
  rw [Scheme.preimage_basicOpen_top]
  generalize E.a.appTop s = a
  have ha := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of D.k)).hom_inv_id a
  change (Scheme.ΓSpecIso (.of D.k)).inv ((Scheme.ΓSpecIso (.of D.k)).hom a) = a at ha
  by_cases h : (Scheme.ΓSpecIso (.of D.k)).hom a = 0
  · rw [h, map_zero] at ha
    subst a
    simp
  · have hu : IsUnit a := ha ▸ (isUnit_iff_ne_zero.mpr h).map (Scheme.ΓSpecIso (.of D.k)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ hu]
    simp [h]
end HartshorneC.OddSplit
