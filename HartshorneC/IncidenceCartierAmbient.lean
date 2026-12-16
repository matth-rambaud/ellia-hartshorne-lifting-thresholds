module

public import HartshorneC.PinchBranchSurface
public import HartshorneC.PinchLineSpecialUnionBaseChange
public import StacksFrontier.RingTheory.Flat.ShortExact

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

theorem comap_inf_of_flat {X Y : Scheme} (q : X ⟶ Y) [Flat q] (I J : Y.IdealSheafData) :
    (I ⊓ J).comap q = I.comap q ⊓ J.comap q := by
  refine le_antisymm (le_inf (Scheme.IdealSheafData.comap_mono q inf_le_left)
    (Scheme.IdealSheafData.comap_mono q inf_le_right)) ?_
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun p : {p : Y.affineOpens × X.affineOpens // p.2.val ≤ q ⁻¹ᵁ p.1.val} => p.val.2) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) (u := (q ⁻¹ᵁ U : Set X)) hxU
        (q ⁻¹ᵁ U).isOpen
    exact Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hxV⟩
  · rintro ⟨⟨U, V⟩, h⟩
    change (I.comap q).ideal V ⊓ (J.comap q).ideal V ≤ ((I ⊓ J).comap q).ideal V
    rw [Stacks.IdealSheaf.ideal_comap_appLE I q U V h,
      Stacks.IdealSheaf.ideal_comap_appLE J q U V h,
      Stacks.IdealSheaf.ideal_comap_appLE (I ⊓ J) q U V h]
    let := (q.appLE U V h).hom.toAlgebra
    have : Module.Flat Γ(Y, U.val) Γ(X, V.val) := q.flat_appLE U.property V.property h
    change (I.ideal U).map (algebraMap Γ(Y, U.val) Γ(X, V.val)) ⊓
      (J.ideal U).map (algebraMap Γ(Y, U.val) Γ(X, V.val)) ≤
      ((I.ideal U) ⊓ (J.ideal U)).map (algebraMap Γ(Y, U.val) Γ(X, V.val))
    have hmap := ideal_smul_top_inf Γ(Y, U.val) (I.ideal U) (J.ideal U) Γ(X, V.val)
    rw [Ideal.smul_top_eq_map, Ideal.smul_top_eq_map, Ideal.smul_top_eq_map] at hmap
    exact fun _ ha => hmap.le ha

theorem productLineIdeal_eq_iInf_of_disjoint {X : Scheme} {ι : Type} [Fintype ι]
    {L : ι → Scheme} (f : ∀ i, L i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) :
    productLineIdeal f = ⨅ i, (f i).ker := by
  classical
  have htop (i j : ι) (hij : i ≠ j) : (f i).ker ⊔ (f j).ker = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_sup]
    apply Closeds.ext
    change (↑(f i).ker.support : Set X) ∩ ↑(f j).ker.support = ∅
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
      (f i).isClosedEmbedding.isClosed_range.closure_eq, (f j).isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.disjoint_iff_inter_eq_empty.mp (hd hij)
  apply Scheme.IdealSheafData.ext
  funext U
  have hprod (s : Finset ι) :
      ((∏ i ∈ s, (f i).ker).ideal U) = ∏ i ∈ s, (f i).ker.ideal U := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Scheme.IdealSheafData.ideal_mul,
        Pi.mul_apply, ih]
  change ((∏ i ∈ (Finset.univ : Finset ι), (f i).ker).ideal U) =
    (⨅ i, (f i).ker).ideal U
  rw [hprod, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  have hcop : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun IsCoprime fun i => (f i).ker.ideal U) := fun i _ j _ hij =>
    Ideal.isCoprime_iff_sup_eq.mpr (congrArg (fun I : X.IdealSheafData => I.ideal U) (htop i j hij))
  simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop

theorem map_productLineIdeal_of_disjoint {X Y : Scheme} (j : X ⟶ Y)
    [IsClosedImmersion j] {ι : Type} [Fintype ι] {L : ι → Scheme}
    (f : ∀ i, L i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) :
    (productLineIdeal f).map j = productLineIdeal (fun i => f i ≫ j) := by
  rw [productLineIdeal_eq_iInf_of_disjoint f hd,
    (Scheme.IdealSheafData.map_gc j).u_iInf,
    productLineIdeal_eq_iInf_of_disjoint _ (fun i l hil => ?_)]
  · simp only [Scheme.IdealSheafData.map_ker]
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    exact Set.disjoint_left.mp (hd hil) ⟨a, rfl⟩ ⟨b, j.isClosedEmbedding.injective hb⟩

theorem map_sup_of_closedImmersion {X Y : Scheme} (j : X ⟶ Y) [IsClosedImmersion j]
    (I J : X.IdealSheafData) :
    (I ⊔ J).map j = I.map j ⊔ J.map j := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
  apply le_antisymm ?_ (Ideal.le_comap_sup _)
  intro a ha
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
  obtain ⟨z, hz⟩ := j.app_surjective U U.property x
  refine Submodule.mem_sup.mpr ⟨z, ?_, a-z, ?_, by ring⟩
  · rw [Ideal.mem_comap, hz]
    exact hx
  · rw [Ideal.mem_comap, map_sub, hz, ← hxy, add_sub_cancel_left]
    exact hy

namespace Configuration

variable {p : ℕ} [NeZero p] {k K : Type} [Field k] [Field K]
    {ι : ZMod p →+* k} (D : Configuration ι)

abbrev ambientLeftIdeal : (polynomialP3 (.of k)).IdealSheafData :=
  productLineIdeal fun a : Option (PrimePoint p) => (D.pivot (.inl a)).embedding

abbrev ambientRightIdeal : (polynomialP3 (.of k)).IdealSheafData :=
  productLineIdeal fun b : Bool ⊕ PrimeLine p => (D.pivot (.inr b)).embedding

/-- The ideal of the fixed union of the two line families in projective space. -/
abbrev ambientUnionIdeal : (polynomialP3 (.of k)).IdealSheafData :=
  D.ambientLeftIdeal ⊓ D.ambientRightIdeal

/-- The ideal of the fixed scheme-theoretic crossing of the two line families. -/
abbrev ambientNodeIdeal : (polynomialP3 (.of k)).IdealSheafData :=
  D.ambientLeftIdeal ⊔ D.ambientRightIdeal

omit [NeZero p] in
theorem comap_pivot_ker (η : k →+* K) (l : LineLabel p) :
    (D.pivot l).embedding.ker.comap (modRed η) = ((D.baseExtend η).pivot l).embedding.ker := by
  let w := D.baseExtend_line η l
  let P := (w ▸ (D.baseExtend η).pivot l : ((D.lineByLabel l).map η).UnitMinor)
  have h := (D.pivot l).embedding_baseChange_cartesian η P
  rw [LineFrame.UnitMinor.embedding_congr_frame w ((D.baseExtend η).pivot l)] at h
  exact (cartier_ker_eq_comap h.flip).symm

theorem ambientLeftIdeal_comap (η : k →+* K) :
    D.ambientLeftIdeal.comap (modRed η) = (D.baseExtend η).ambientLeftIdeal := by
  rw [ambientLeftIdeal, comap_productLineIdeal]
  exact Finset.prod_congr rfl fun a _ => D.comap_pivot_ker η (.inl a)

theorem ambientRightIdeal_comap (η : k →+* K) :
    D.ambientRightIdeal.comap (modRed η) = (D.baseExtend η).ambientRightIdeal := by
  rw [ambientRightIdeal, comap_productLineIdeal]
  exact Finset.prod_congr rfl fun a _ => D.comap_pivot_ker η (.inr a)

theorem ambientUnionIdeal_comap (η : k →+* K) :
    D.ambientUnionIdeal.comap (modRed η) = (D.baseExtend η).ambientUnionIdeal := by
  have hη : η.Flat := by
    unfold RingHom.Flat
    let : Algebra k K := η.toAlgebra
    infer_instance
  have hspec : Flat (Spec.map (CommRingCat.ofHom η)) := Flat.SpecMap_iff.mpr hη
  have : Flat (modRed η) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (isPullback_projModelToSpec k K 3 η) hspec
  rw [ambientUnionIdeal, comap_inf_of_flat,
    D.ambientLeftIdeal_comap η, D.ambientRightIdeal_comap η]

theorem ambientNodeIdeal_comap (η : k →+* K) :
    D.ambientNodeIdeal.comap (modRed η) = (D.baseExtend η).ambientNodeIdeal := by
  rw [ambientNodeIdeal, Scheme.IdealSheafData.comap_sup,
    D.ambientLeftIdeal_comap η, D.ambientRightIdeal_comap η]

end Configuration

namespace LabelledSurface

open HartshorneC.Configuration

variable {p d : ℕ} [NeZero p] {k K : Type} [Field k] [Field K]
    {ι : ZMod p →+* k} (D : Configuration ι) (η : k →+* K)
    {q : grading K d} (F : LabelledSurface (D.baseExtend η) q)

theorem leftIdeal_map :
    F.leftIdeal.map (projectiveHypersurfaceι q) = (D.baseExtend η).ambientLeftIdeal := by
  let (a : Option (PrimePoint p)) := F.closed (.inl a)
  rw [leftIdeal, map_productLineIdeal_of_disjoint _ _ F.leftDisjoint]
  exact Finset.prod_congr rfl fun a _ => congrArg Scheme.Hom.ker (F.hom (.inl a))

theorem rightIdeal_map :
    F.rightIdeal.map (projectiveHypersurfaceι q) = (D.baseExtend η).ambientRightIdeal := by
  let (b : Bool ⊕ PrimeLine p) := F.closed (.inr b)
  rw [rightIdeal, map_productLineIdeal_of_disjoint _ _ F.rightDisjoint]
  exact Finset.prod_congr rfl fun b _ => congrArg Scheme.Hom.ker (F.hom (.inr b))

theorem ambientUnionIdeal_eq :
    D.ambientUnionIdeal.comap (modRed η) =
      (F.unionIdeal.subschemeι ≫ projectiveHypersurfaceι q).ker := by
  rw [D.ambientUnionIdeal_comap η, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    F.unionIdeal_eq_inf, Scheme.IdealSheafData.map_inf,
    F.leftIdeal_map D η, F.rightIdeal_map D η]

theorem ambientNodeIdeal_eq :
    D.ambientNodeIdeal.comap (modRed η) =
      ((F.leftIdeal ⊔ F.rightIdeal).subschemeι ≫ projectiveHypersurfaceι q).ker := by
  rw [D.ambientNodeIdeal_comap η, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    map_sup_of_closedImmersion, F.leftIdeal_map D η, F.rightIdeal_map D η]

end LabelledSurface
end HartshorneC
