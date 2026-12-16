module

public import HartshorneC.FullSurfaceLocal
public import HartshorneC.IncidenceCartierAmbient
public import HartshorneC.IncidenceCartierAmbientEvaluation

/-! Fixed ambient ideals and rational-node evaluation for the full arrangement. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open HartshorneC.BranchSheaf Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Configuration

variable {σ : Shape} {k K : Type} [Field k] [Field K]
    (D : Configuration σ k)

abbrev ambientLeftIdeal : (polynomialP3 (.of k)).IdealSheafData :=
  productLineIdeal fun a : σ.Left => (D.pivot (.inl a)).embedding

abbrev ambientRightIdeal : (polynomialP3 (.of k)).IdealSheafData :=
  productLineIdeal fun b : σ.Right => (D.pivot (.inr b)).embedding

/-- The ideal of the fixed union of the two line families in projective space. -/
abbrev ambientUnionIdeal : (polynomialP3 (.of k)).IdealSheafData :=
  D.ambientLeftIdeal ⊓ D.ambientRightIdeal

/-- The ideal of the fixed scheme-theoretic crossing of the two line families. -/
abbrev ambientNodeIdeal : (polynomialP3 (.of k)).IdealSheafData :=
  D.ambientLeftIdeal ⊔ D.ambientRightIdeal

theorem comap_pivot_ker (η : k →+* K) (l : σ.LineLabel) :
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

section AmbientIdeals

open HartshorneC.Configuration

variable {σ : Shape} {d : ℕ} {k K : Type} [Field k] [Field K]
    (D : Configuration σ k) (η : k →+* K)
    {q : grading K d} (F : LabelledSurface (D.baseExtend η) q)

theorem leftIdeal_map :
    F.leftIdeal.map (projectiveHypersurfaceι q) = (D.baseExtend η).ambientLeftIdeal := by
  let (a : σ.Left) := F.closed (.inl a)
  rw [leftIdeal, map_productLineIdeal_of_disjoint _ _ F.leftDisjoint]
  exact Finset.prod_congr rfl fun a _ => congrArg Scheme.Hom.ker (F.hom (.inl a))

theorem rightIdeal_map :
    F.rightIdeal.map (projectiveHypersurfaceι q) = (D.baseExtend η).ambientRightIdeal := by
  let (b : σ.Right) := F.closed (.inr b)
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

end AmbientIdeals

section Nodes

variable {σ : Shape} {d : ℕ} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)

abbrev nodeIdeal : (projectiveHypersurface q).IdealSheafData := F.leftIdeal ⊔ F.rightIdeal

theorem nodeIdeal_support :
    (F.nodeIdeal.support : Set (projectiveHypersurface q)) = Set.range F.nodeStalkPoint := by
  let (a : σ.Left) := F.closed (.inl a)
  let (b : σ.Right) := F.closed (.inr b)
  rw [nodeIdeal, Scheme.IdealSheafData.support_sup, Closeds.coe_inf]
  rw [leftIdeal, rightIdeal, support_productLineIdeal_eq, support_productLineIdeal_eq]
  exact F.points.2.trans (congrArg Set.range (funext F.nodeStalkPoint_eq_left)).symm

theorem nodeStalkPoint_injective : Function.Injective F.nodeStalkPoint := by
  intro m n h
  exact F.points.1 ((F.nodeStalkPoint_eq_left m).symm.trans (h.trans (F.nodeStalkPoint_eq_left n)))

def nodeInclusion (n : σ.NodeLabel) : Spec (.of k) ⟶ F.nodeIdeal.subscheme := by
  let a := productLineComponent (fun i : σ.Left => F.line (.inl i)) n.1.1
  let b := productLineComponent (fun i : σ.Right => F.line (.inr i)) n.1.2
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
theorem nodeInclusion_fac (n : σ.NodeLabel) :
    F.nodeInclusion n ≫ F.nodeIdeal.subschemeι = F.nodeSection n :=
  IsClosedImmersion.lift_fac _ _ _

abbrev nodePoint (n : σ.NodeLabel) : F.nodeIdeal.subscheme :=
  F.nodeInclusion n (IsLocalRing.closedPoint k)

theorem nodePoint_fac (n : σ.NodeLabel) :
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

end Nodes

section Evaluation

variable {σ : Shape} {d : ℕ} {k K : Type} [Field k] [Field K]
    (D : Configuration σ k) (η : k →+* K)
    {q : grading K d} (F : LabelledSurface (D.baseExtend η) q)

abbrev ambientNodeScheme : Scheme := (D.ambientNodeIdeal.comap (modRed η)).subscheme

/-- The fixed node scheme identifies with the crossing scheme on the
chosen containing surface. -/
def ambientNodeIso : ambientNodeScheme D η ≅ F.nodeIdeal.subscheme := by
  let a := (D.ambientNodeIdeal.comap (modRed η)).subschemeι
  let b := F.nodeIdeal.subschemeι ≫ projectiveHypersurfaceι q
  have hker : b.ker = a.ker := (F.ambientNodeIdeal_eq D η).symm.trans
    (Scheme.IdealSheafData.ker_subschemeι _).symm
  let j := IsClosedImmersion.lift b a hker.le
  have : IsIso j := IsClosedImmersion.isIso_lift b a hker
  exact asIso j

include F in
theorem ambientNodeScheme_isAffine : IsAffine (ambientNodeScheme D η) :=
  have := F.nodeScheme_isAffine
  IsAffine.of_isIso (F.ambientNodeIso D η).hom

def ambientNodeEmbedding : ambientNodeScheme D η ⟶ projectiveHypersurface q :=
  (F.ambientNodeIso D η).hom ≫ F.nodeIdeal.subschemeι

theorem ambientNodeEmbedding_fac :
    F.ambientNodeEmbedding D η ≫ projectiveHypersurfaceι q =
      (D.ambientNodeIdeal.comap (modRed η)).subschemeι := by
  unfold ambientNodeEmbedding ambientNodeIso
  rw [Category.assoc]
  exact IsClosedImmersion.lift_fac _ _ _

def ambientNodeSection (n : σ.NodeLabel) : Spec (.of K) ⟶ ambientNodeScheme D η :=
  F.nodeInclusion n ≫ (F.ambientNodeIso D η).inv

@[reassoc (attr := simp)]
theorem ambientNodeSection_fac (n : σ.NodeLabel) :
    F.ambientNodeSection D η n ≫ F.ambientNodeEmbedding D η = F.nodeSection n := by
  rw [ambientNodeSection, ambientNodeEmbedding, Category.assoc, Iso.inv_hom_id_assoc, F.nodeInclusion_fac]

abbrev ambientNodePoint (n : σ.NodeLabel) : ambientNodeScheme D η :=
  F.ambientNodeSection D η n (IsLocalRing.closedPoint K)

theorem ambientNodePoint_fac (n : σ.NodeLabel) :
    F.ambientNodeEmbedding D η (F.ambientNodePoint D η n) = F.nodeStalkPoint n :=
  congrArg (fun φ : Spec (.of K) ⟶ projectiveHypersurface q =>
    φ (IsLocalRing.closedPoint K)) (F.ambientNodeSection_fac D η n)

theorem ambientNodePoint_bijective : Function.Bijective (F.ambientNodePoint D η) :=
  ((F.ambientNodeIso D η).inv.homeomorph.bijective).comp F.nodePoint_bijective

theorem ambientNodeSection_structure (n : σ.NodeLabel) :
    F.ambientNodeSection D η n ≫ F.ambientNodeEmbedding D η ≫ surfaceMap q = 𝟙 _ := by
  rw [← Category.assoc, F.ambientNodeSection_fac, F.nodeSection_structure]

theorem ambientNodeGlobalEval_surjective (n : σ.NodeLabel) :
    Function.Surjective (rationalGlobalEval (F.ambientNodeSection D η n)) :=
  rationalGlobalEval_surjective _ _ (F.ambientNodeSection_structure D η n)

theorem ambientNodeGlobalEval_kernels_injective :
    Function.Injective fun n => RingHom.ker (rationalGlobalEval (F.ambientNodeSection D η n)) := by
  have := F.ambientNodeScheme_isAffine D η
  let f := F.ambientNodeEmbedding D η ≫ surfaceMap q
  let (n : σ.NodeLabel) : IsClosedImmersion (F.ambientNodeSection D η n) :=
    isClosedImmersion_of_comp_eq_id f _ (F.ambientNodeSection_structure D η n)
  intro m n h
  exact (F.ambientNodePoint_bijective D η).injective (rationalGlobalEval_kernels_separate _ _ h)

theorem cartierFramedNode_residue_eq (n : σ.NodeLabel) :
    (F.cartierFramedNode F.doubleUnionTwist n).residue = (Scheme.stalkClosedPointTo (F.nodeSection n)).hom := by
  let N := F.cartierFramedNode F.doubleUnionTwist n
  let f := surfaceMap q
  let ρ := (Scheme.stalkClosedPointTo (F.nodeSection n)).hom
  have hsurj : Function.Surjective N.residue :=
    fun a => ⟨baseStalkScalar f (F.nodeStalkPoint n) a, N.residueOnBase a⟩
  have hker : RingHom.ker N.residue = RingHom.ker ρ :=
    (IsLocalRing.ker_eq_maximalIdeal N.residue hsurj).trans
      (ker_rational_stalkClosedPointTo (F.nodeSection n)).symm
  ext x
  let a := N.residue x
  let b := baseStalkScalar f (F.nodeStalkPoint n) a
  have hb : x - b ∈ RingHom.ker N.residue := by
    rw [RingHom.mem_ker, map_sub, N.residueOnBase, sub_self]
  have hb' : ρ (x - b) = 0 := RingHom.mem_ker.mp (hker ▸ hb)
  rw [map_sub, sub_eq_zero,
    rational_stalkClosedPointTo_onBase f (F.nodeSection n) (F.nodeSection_structure n)] at hb'
  exact hb'.symm

def ambientCartierFramedNode (n : σ.NodeLabel) :
    FramedNode (surfaceMap q)
      (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal)
      (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal)
      (F.ambientNodeEmbedding D η (F.ambientNodePoint D η n)) :=
  (F.ambientNodePoint_fac D η n).symm ▸ F.cartierFramedNode F.doubleUnionTwist n

theorem ambientNodeResidue_comp (n : σ.NodeLabel) :
    (Scheme.stalkClosedPointTo (F.ambientNodeSection D η n)).hom.comp
      ((F.ambientNodeEmbedding D η).stalkMap (F.ambientNodePoint D η n)).hom =
      (F.ambientCartierFramedNode D η n).residue := by
  have hcomp := congrArg CommRingCat.Hom.hom (Scheme.stalkClosedPointTo_comp
    (F.ambientNodeSection D η n) (F.ambientNodeEmbedding D η))
  have hcast := rationalStalk_cast (F.ambientNodeSection_fac D η n)
  let h := F.ambientNodePoint_fac D η n
  have hr := congrArg (fun (t : (projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n) →+* K) =>
    (h.symm ▸ t : (projectiveHypersurface q).presheaf.stalk
      (F.ambientNodeEmbedding D η (F.ambientNodePoint D η n)) →+* K))
    (F.cartierFramedNode_residue_eq D η n)
  exact hcomp.symm.trans (hcast.symm.trans (hr.symm.trans
    (framedNode_residue_cast h (F.cartierFramedNode F.doubleUnionTwist n)).symm))

end Evaluation

end LabelledSurface

#print axioms LabelledSurface.ambientUnionIdeal_eq
#print axioms LabelledSurface.ambientNodeResidue_comp

end HartshorneC.Full
