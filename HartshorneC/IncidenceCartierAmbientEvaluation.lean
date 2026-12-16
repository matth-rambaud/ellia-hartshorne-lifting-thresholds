module

public import HartshorneC.IncidenceCartierAmbient
public import HartshorneC.IncidenceCartierAmbientNodes

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open HartshorneC.Configuration HartshorneC.BranchSheaf Stacks.ProjectiveCohomology

namespace HartshorneC

variable {k : Type} [Field k] {X : Scheme}

/-- Evaluate a global function at a rational point. -/
def rationalGlobalEval (s : Spec (.of k) ⟶ X) : Γ(X, ⊤) →+* k :=
  (s.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

theorem rationalGlobalEval_surjective (s : Spec (.of k) ⟶ X) (f : X ⟶ Spec (.of k))
    (h : s ≫ f = 𝟙 _) : Function.Surjective (rationalGlobalEval s) := by
  intro a
  refine ⟨((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom a, ?_⟩
  have he : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ s.appTop ≫
      (Scheme.ΓSpecIso (.of k)).hom = 𝟙 _ := by
    rw [← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, h]
    simp
  exact congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of k => h.hom a) he

theorem rationalGlobalEval_eq_stalk (s : Spec (.of k) ⟶ X) :
    rationalGlobalEval s = (Scheme.stalkClosedPointTo s).hom.comp
      (X.presheaf.germ ⊤ (s (IsLocalRing.closedPoint k)) (Opens.mem_top _)).hom := by
  have h := s.germ_stalkMap ⊤ (IsLocalRing.closedPoint k) (Opens.mem_top
    (s (IsLocalRing.closedPoint k)))
  let e := (stalkClosedPointIso (.of k)).hom
  have hc : X.presheaf.germ ⊤ (s (IsLocalRing.closedPoint k)) (Opens.mem_top _) ≫
      Scheme.stalkClosedPointTo s = s.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom := by
    change _ ≫ (s.stalkMap (IsLocalRing.closedPoint k) ≫ e) = _
    rw [← Category.assoc, h, Category.assoc]
    exact congrArg (s.appTop ≫ ·) (germ_stalkClosedPointIso_hom (.of k))
  exact (congrArg CommRingCat.Hom.hom hc).symm

theorem rationalGlobalEval_ker (s : Spec (.of k) ⟶ X) :
    RingHom.ker (rationalGlobalEval s) = RingHom.ker s.appTop.hom := by
  ext a
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  change e (s.appTop.hom a) = 0 ↔ s.appTop.hom a = 0
  exact ⟨fun h => e.injective (h.trans (map_zero e).symm), fun h => by rw [h, map_zero]⟩

theorem rationalGlobalEval_kernels_separate [IsAffine X] (s t : Spec (.of k) ⟶ X)
    [IsClosedImmersion s] [IsClosedImmersion t]
    (h : RingHom.ker (rationalGlobalEval s) = RingHom.ker (rationalGlobalEval t)) :
    s (IsLocalRing.closedPoint k) = t (IsLocalRing.closedPoint k) := by
  rw [rationalGlobalEval_ker, rationalGlobalEval_ker] at h
  have hk : s.ker = t.ker := by
    rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine, h]
  have hs := congrArg (fun I : X.IdealSheafData => (I.support : Set X)) hk
  rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq,
    t.isClosedEmbedding.isClosed_range.closure_eq] at hs
  have hm : s (IsLocalRing.closedPoint k) ∈ Set.range t := hs ▸ Set.mem_range_self _
  obtain ⟨x, hx⟩ := hm
  exact hx.symm.trans (congrArg t (Subsingleton.elim x (IsLocalRing.closedPoint k)))

theorem rationalStalk_cast {s t : Spec (.of k) ⟶ X} (h : s = t) :
    ((congrArg (fun g : Spec (.of k) ⟶ X => g (IsLocalRing.closedPoint k)) h).symm ▸
        (Scheme.stalkClosedPointTo t).hom :
      X.presheaf.stalk (s (IsLocalRing.closedPoint k)) →+* k) =
      (Scheme.stalkClosedPointTo s).hom := by
  subst t
  rfl

theorem framedNode_residue_cast {f : X ⟶ Spec (.of k)}
    {A B M : X.Modules} {a : A ⟶ M} {b : B ⟶ M}
    {x y : X} (h : x = y) (N : FramedNode f a b y) :
    (h.symm ▸ N : FramedNode f a b x).residue =
      (h.symm ▸ N.residue : X.presheaf.stalk x →+* k) := by
  subst y
  rfl

namespace LabelledSurface

variable {p d : ℕ} [NeZero p] {k K : Type} [Field k] [Field K]
    {ι : ZMod p →+* k} (D : Configuration ι) (η : k →+* K)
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

def ambientNodeSection (n : NodeLabel (η.comp ι)) : Spec (.of K) ⟶ ambientNodeScheme D η :=
  F.nodeInclusion n ≫ (F.ambientNodeIso D η).inv

@[reassoc (attr := simp)]
theorem ambientNodeSection_fac (n : NodeLabel (η.comp ι)) :
    F.ambientNodeSection D η n ≫ F.ambientNodeEmbedding D η = F.nodeSection n := by
  rw [ambientNodeSection, ambientNodeEmbedding, Category.assoc, Iso.inv_hom_id_assoc, F.nodeInclusion_fac]

abbrev ambientNodePoint (n : NodeLabel (η.comp ι)) : ambientNodeScheme D η :=
  F.ambientNodeSection D η n (IsLocalRing.closedPoint K)

theorem ambientNodePoint_fac (n : NodeLabel (η.comp ι)) :
    F.ambientNodeEmbedding D η (F.ambientNodePoint D η n) = F.nodeStalkPoint n :=
  congrArg (fun φ : Spec (.of K) ⟶ projectiveHypersurface q =>
    φ (IsLocalRing.closedPoint K)) (F.ambientNodeSection_fac D η n)

theorem ambientNodePoint_bijective : Function.Bijective (F.ambientNodePoint D η) :=
  ((F.ambientNodeIso D η).inv.homeomorph.bijective).comp F.nodePoint_bijective

theorem ambientNodeSection_structure (n : NodeLabel (η.comp ι)) :
    F.ambientNodeSection D η n ≫ F.ambientNodeEmbedding D η ≫ surfaceMap q = 𝟙 _ := by
  rw [← Category.assoc, F.ambientNodeSection_fac, F.nodeSection_structure]

theorem ambientNodeGlobalEval_surjective (n : NodeLabel (η.comp ι)) :
    Function.Surjective (rationalGlobalEval (F.ambientNodeSection D η n)) :=
  rationalGlobalEval_surjective _ _ (F.ambientNodeSection_structure D η n)

theorem ambientNodeGlobalEval_kernels_injective :
    Function.Injective fun n => RingHom.ker (rationalGlobalEval (F.ambientNodeSection D η n)) := by
  have := F.ambientNodeScheme_isAffine D η
  let f := F.ambientNodeEmbedding D η ≫ surfaceMap q
  let (n : NodeLabel (η.comp ι)) : IsClosedImmersion (F.ambientNodeSection D η n) :=
    isClosedImmersion_of_comp_eq_id f _ (F.ambientNodeSection_structure D η n)
  intro m n h
  exact (F.ambientNodePoint_bijective D η).injective (rationalGlobalEval_kernels_separate _ _ h)

theorem cartierFramedNode_residue_eq (n : NodeLabel (η.comp ι)) :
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

def ambientCartierFramedNode (n : NodeLabel (η.comp ι)) :
    FramedNode (surfaceMap q)
      (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal)
      (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal)
      (F.ambientNodeEmbedding D η (F.ambientNodePoint D η n)) :=
  (F.ambientNodePoint_fac D η n).symm ▸ F.cartierFramedNode F.doubleUnionTwist n

theorem ambientNodeResidue_comp (n : NodeLabel (η.comp ι)) :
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

end LabelledSurface
end HartshorneC
