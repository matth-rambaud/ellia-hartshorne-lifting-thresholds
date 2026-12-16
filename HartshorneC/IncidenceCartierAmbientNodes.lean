module

public import HartshorneC.IncidenceCartierRecover
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open HartshorneC.Configuration HartshorneC.BranchSheaf

namespace HartshorneC

theorem support_productLineIdeal_eq {X : Scheme} {ι : Type} [Fintype ι] {L : ι → Scheme}
    (f : ∀ i, L i ⟶ X) [∀ i, IsClosedImmersion (f i)] :
    ((productLineIdeal f).support : Set X) = ⋃ i, Set.range (f i) := by
  classical
  have hs (s : Finset ι) :
      (((∏ i ∈ s, (f i).ker) : X.IdealSheafData).support : Set X) = ⋃ i ∈ s, Set.range (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Scheme.IdealSheafData.support_mul, Closeds.coe_sup, ih,
        Scheme.Hom.support_ker, (f j).isClosedEmbedding.isClosed_range.closure_eq]
      simp
  simpa only [Finset.mem_univ, Set.iUnion_true] using hs Finset.univ

namespace LabelledSurface

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)

abbrev nodeIdeal : (projectiveHypersurface q).IdealSheafData := F.leftIdeal ⊔ F.rightIdeal

theorem nodeIdeal_support :
    (F.nodeIdeal.support : Set (projectiveHypersurface q)) = Set.range F.nodeStalkPoint := by
  let (a : Option (PrimePoint p)) := F.closed (.inl a)
  let (b : Bool ⊕ PrimeLine p) := F.closed (.inr b)
  rw [nodeIdeal, Scheme.IdealSheafData.support_sup, Closeds.coe_inf]
  rw [leftIdeal, rightIdeal, support_productLineIdeal_eq, support_productLineIdeal_eq]
  exact F.points.2.trans (congrArg Set.range (funext F.nodeStalkPoint_eq_left)).symm

omit [NeZero p] in
theorem nodeStalkPoint_injective : Function.Injective F.nodeStalkPoint := by
  intro m n h
  exact F.points.1 ((F.nodeStalkPoint_eq_left m).symm.trans (h.trans (F.nodeStalkPoint_eq_left n)))

def nodeInclusion (n : NodeLabel ι) : Spec (.of k) ⟶ F.nodeIdeal.subscheme := by
  let a := productLineComponent (fun i : Option (PrimePoint p) => F.line (.inl i)) n.1.1
  let b := productLineComponent (fun i : Bool ⊕ PrimeLine p => F.line (.inr i)) n.1.2
  have ha : F.s n ≫ a ≫ F.leftIdeal.subschemeι = F.nodeSection n := by
    rw [productLineComponent_ι]
    exact (F.nodeCart n).w
  have hb : F.t n ≫ b ≫ F.rightIdeal.subschemeι = F.nodeSection n := by
    rw [productLineComponent_ι]
    rfl
  refine IsClosedImmersion.lift F.nodeIdeal.subschemeι (F.nodeSection n) ?_
  rw [Scheme.IdealSheafData.ker_subschemeι]
  refine sup_le ?_ ?_
  · rw [← Scheme.IdealSheafData.ker_subschemeι F.leftIdeal, ← ha, ← Category.assoc]
    exact Scheme.Hom.le_ker_comp _ _
  · rw [← Scheme.IdealSheafData.ker_subschemeι F.rightIdeal, ← hb, ← Category.assoc]
    exact Scheme.Hom.le_ker_comp _ _

@[reassoc (attr := simp)]
theorem nodeInclusion_fac (n : NodeLabel ι) :
    F.nodeInclusion n ≫ F.nodeIdeal.subschemeι = F.nodeSection n :=
  IsClosedImmersion.lift_fac _ _ _

abbrev nodePoint (n : NodeLabel ι) : F.nodeIdeal.subscheme :=
  F.nodeInclusion n (IsLocalRing.closedPoint k)

theorem nodePoint_fac (n : NodeLabel ι) :
    F.nodeIdeal.subschemeι (F.nodePoint n) = F.nodeStalkPoint n :=
  congrArg (fun h : Spec (.of k) ⟶ projectiveHypersurface q => h (IsLocalRing.closedPoint k))
    (F.nodeInclusion_fac n)

theorem nodePoint_bijective : Function.Bijective F.nodePoint := by
  constructor
  · intro m n h
    apply F.nodeStalkPoint_injective
    rw [← F.nodePoint_fac m, ← F.nodePoint_fac n, h]
  · intro x
    have hx : F.nodeIdeal.subschemeι x ∈ (F.nodeIdeal.support : Set (projectiveHypersurface q)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self x
    rw [F.nodeIdeal_support] at hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, F.nodeIdeal.subschemeι.isClosedEmbedding.injective ((F.nodePoint_fac n).trans hn)⟩

theorem nodeScheme_isAffine : IsAffine F.nodeIdeal.subscheme := by
  have : Finite F.nodeIdeal.subscheme := Finite.of_surjective _ F.nodePoint_bijective.surjective
  have : T1Space F.nodeIdeal.subscheme := ⟨fun x => by
    obtain ⟨n, rfl⟩ := F.nodePoint_bijective.surjective x
    have hclosed : IsClosed ({F.nodeStalkPoint n} : Set (projectiveHypersurface q)) := F.node_isClosed n
    have h := hclosed.preimage F.nodeIdeal.subschemeι.continuous
    rw [← F.nodePoint_fac n] at h
    have he : F.nodeIdeal.subschemeι ⁻¹' {F.nodeIdeal.subschemeι (F.nodePoint n)} =
        {F.nodePoint n} := by
      ext y
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using
        ⟨fun hy => F.nodeIdeal.subschemeι.isClosedEmbedding.injective hy,
          congrArg (fun z => F.nodeIdeal.subschemeι z)⟩
    exact he ▸ h⟩
  infer_instance

end LabelledSurface
end HartshorneC
