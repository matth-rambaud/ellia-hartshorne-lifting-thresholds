module

public import HartshorneC.IncidenceCartierPole
public import HartshorneC.IncidenceCartierRadical
public import HartshorneC.RatioLast
public import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections
public import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.TensorOfGeneratorTorsors

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HartshorneC.Cech HartshorneC.BranchSheaf Stacks.Divisors
open Stacks.Cohomology.Generators Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct

namespace HartshorneC.Ratios

universe u

theorem exists_preimage_of_affine_cokernel_zero {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) (U : X.affineOpens)
    (y : Γ(N, U.val)) (hy : (cokernel.π (C := X.Modules) f).app U.val y = 0) :
    ∃ x : Γ(M, U.val), f.app U.val x = y := by
  let T : X.Modules ⥤ ModuleCat Γ(X, U.val) := SheafOfModules.evaluation X.ringCatSheaf (op U.val)
  let _ : T.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let _ : PreservesFiniteLimits T :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (op U.val)
  have : (Abelian.image (C := X.Modules) f).IsQuasicoherent := by
    dsimp [Abelian.image]
    infer_instance
  have hs := surjective_app_of_epi_of_isAffineOpen
    (Abelian.factorThruImage (C := X.Modules) f) U.property
  have hex := (ShortComplex.exact_kernel (C := X.Modules)
    (cokernel.π (C := X.Modules) f)).map_of_mono_of_preservesKernel T inferInstance inferInstance
  have hh := (ShortComplex.moduleCat_exact_iff _).mp hex
  obtain ⟨z, hz⟩ := hh y hy
  obtain ⟨x, hx⟩ := hs z
  refine ⟨x, ?_⟩
  have he := congrArg (fun g : M ⟶ N => g.app U.val x) (Abelian.image.fac (C := X.Modules) f)
  exact he.symm.trans ((congrArg (fun z => (kernel.ι (C := X.Modules)
    (cokernel.π (C := X.Modules) f)).app U.val z) hx).trans hz)

namespace CartierChart

variable {X : Scheme.{u}} {I K : X.IdealSheafData} {U : X.Opens}

def idealGeneratorSections (E : CartierChart I U) :
    GeneratorSections X.toRingedSpace (idealBranchModule I) U := by
  refine ⟨E.basis.e, fun W h => ?_⟩
  exact bijective_smulSectionMap_resSection I ⟨U, E.affine⟩ E.span_eq
    E.regular.mem_nonZeroDivisors E.basis_inclusion (op (Over.mk (homOfLE h)))

def poleGeneratorSections (C : CartierChart K U) :
    GeneratorSections X.toRingedSpace (divisorSheaf K) U := by
  refine ⟨C.basis.lam, fun W h => ?_⟩
  let e := C.poleCoordLinear h
  let b := C.basis.restrict (homOfLE h)
  have he : e b.lam = 1 := b.eval_self
  have heq : ∀ t : Γ(X, W), e.symm t = t • (show Γ(divisorSheaf K, W) from b.lam) := by
    intro t
    apply e.injective
    rw [e.apply_symm_apply, e.map_smul, he, smul_eq_mul, mul_one]
  have hf := funext heq
  exact hf ▸ e.symm.bijective

theorem twistedBranch_lift (C : CartierChart K U) (E : CartierChart I U)
    {W : X.Opens} (h : W ≤ U) (s : (sections W).obj (divisorSheaf K))
    (hs : restrict h E.equation ∣ C.poleCoord h s) :
    ∃ t, (sections W).map (twistedBranchInclusion (divisorSheaf K) I) t = s := by
  obtain ⟨w, hw⟩ := hs
  let a : Γ(divisorSheaf K, W) := (C.poleCoord h).symm w
  let b : (idealBranchModule I).val.obj (op W) :=
    (idealBranchModule I).val.map (homOfLE h).op E.basis.e
  refine ⟨(PresheafOfModules.tensorSheafUnit (divisorSheaf K) (idealBranchModule I)).app
    (op W) (a ⊗ₜ b), ?_⟩
  apply (C.poleCoord h).injective
  refine (congrArg (C.poleCoord h)
    (twistedBranchInclusion_app_tensor (divisorSheaf K) I W a b)).trans ?_
  exact (C.poleCoord_smul h _ a).trans
    ((congrArg (fun z : Γ(X, W) => z * C.poleCoord h a) (E.basis_restrict_inclusion h)).trans
      ((congrArg (fun z : Γ(X, W) => restrict h E.equation * z)
        ((C.poleCoord h).apply_symm_apply w)).trans hw.symm))

/-- Every section in the twisted branch has a coordinate divisible by that
branch equation on the affine chart. -/
theorem twistedBranch_coordinate_mem (C : CartierChart K U) (E : CartierChart I U)
    (t : (sections U).obj (twistedBranchModule (divisorSheaf K) I)) :
    C.poleCoord le_rfl ((sections U).map (twistedBranchInclusion (divisorSheaf K) I) t) ∈
      Ideal.span {E.equation} := by
  let M := divisorSheaf K
  let N := idealBranchModule I
  let a : Γ(M, U) := C.basis.lam
  let b : Γ(N, U) := E.basis.e
  let z : Γ(twistedBranchModule M I, U) :=
    (PresheafOfModules.tensorSheafUnit M N).app (op U) (a ⊗ₜ b)
  have hgen : Function.Bijective (fun w : Γ(X, U) => w • z) :=
    bijective_smul_toTensorSheafSection X.toRingedSpace M N U
      C.poleGeneratorSections E.idealGeneratorSections
  obtain ⟨w, hw⟩ := hgen.surjective t
  let j := twistedBranchInclusion (divisorSheaf K) I
  change C.poleCoord le_rfl (j.app U t) ∈ _
  rw [← hw, Scheme.Modules.Hom.app_smul, C.poleCoord_smul]
  have hij : j.app U z = idealInclusionValue I U b • a :=
    twistedBranchInclusion_app_tensor M I U a b
  rw [hij, C.poleCoord_smul]
  have he : idealInclusionValue I U b = E.equation := E.basis_inclusion
  rw [he]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem quotient_coordinate_mem (C : CartierChart K U) {J : X.IdealSheafData}
    (E : CartierChart I U) (B : CartierChart J U)
    (hK : IsEffectiveCartierDivisor K) (hI : IsEffectiveCartierDivisor I)
    (hJ : IsEffectiveCartierDivisor J)
    (s : (sections U).obj (divisorSheaf K))
    (hs : (sections U).map (toNodes (twistedBranchInclusion (divisorSheaf K) I)
      (twistedBranchInclusion (divisorSheaf K) J)) s = 0) :
    C.poleCoord le_rfl s ∈ Ideal.span ({E.equation, B.equation} : Set Γ(X, U)) := by
  have : IsEffectiveCartierDivisor K := hK
  let M := divisorSheaf K
  let A := twistedBranchModule M I
  let B' := twistedBranchModule M J
  let a := twistedBranchInclusion M I
  let b := twistedBranchInclusion M J
  have hA : A.IsQuasicoherent := twistedBranchModule_quasicoherent M I hI
  have hB : B'.IsQuasicoherent := twistedBranchModule_quasicoherent M J hJ
  have : M.IsQuasicoherent := cartierFrame_quasicoherent M
  have : (A ⊞ B').IsQuasicoherent :=
    Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod A B' hA hB
  obtain ⟨v, hv⟩ := exists_preimage_of_affine_cokernel_zero (biprod.desc a b) ⟨U, C.affine⟩ s hs
  have hsum : biprod.desc a b = biprod.fst ≫ a + biprod.snd ≫ b := by
    apply biprod.hom_ext' <;> simp
  change (sections U).map (biprod.desc a b) v = s at hv
  rw [hsum] at hv
  let l := (sections U).map (biprod.fst : A ⊞ B' ⟶ A) v
  let r := (sections U).map (biprod.snd : A ⊞ B' ⟶ B') v
  change (sections U).map a l + (sections U).map b r = s at hv
  rw [← hv, map_add, ← Set.singleton_union, Ideal.span_union]
  have hl : Ideal.span {E.equation} ≤ Ideal.span {E.equation} ⊔ Ideal.span {B.equation} :=
    le_sup_left
  have hr : Ideal.span {B.equation} ≤ Ideal.span {E.equation} ⊔ Ideal.span {B.equation} :=
    le_sup_right
  exact Ideal.add_mem _ (hl (C.twistedBranch_coordinate_mem E _))
    (hr (C.twistedBranch_coordinate_mem B _))

end CartierChart

namespace Atlas

variable {S T : Scheme.{u}} {J : Type u} {g : S ⟶ T}
    {V : J → T.Opens} {r : ℕ} (H : Atlas g V r)

theorem branchChartsOfProduct (I J' : S.IdealSheafData)
    (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, I.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, J'.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i})
    (hw : ∀ i j, restrict (g.preimage_mono inf_le_right) (H.x₀ j * H.y₀ j) =
      H.W i j * restrict (g.preimage_mono inf_le_left) (H.x₀ i * H.y₀ i))
    (hI : IsEffectiveCartierDivisor I) (hJ : IsEffectiveCartierDivisor J')
    (hrad : ∀ i, ((I ⊔ J').ideal ⟨g ⁻¹ᵁ V i, affine i⟩).IsRadical) :
    BranchCharts (H.poleFrameOfProduct I J' 2 affine hx hy hw)
      (twistedBranchInclusion (divisorSheaf ((I * J')^2)) I)
      (twistedBranchInclusion (divisorSheaf ((I * J')^2)) J') := by
  let K := (I * J')^2
  let C (i : J) : CartierChart K (g ⁻¹ᵁ V i) :=
    ⟨affine i, (H.x₀ i * H.y₀ i)^2, (H.regular_product i).pow 2, by
      change ((I * J') ^ 2).ideal _ = _
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ideal_mul,
        Pi.mul_apply, hx i, hy i, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow]⟩
  let E (i : J) : CartierChart I (g ⁻¹ᵁ V i) :=
    ⟨affine i, H.x₀ i, (H.regular_product i).of_mul_left, hx i⟩
  let B (i : J) : CartierChart J' (g ⁻¹ᵁ V i) :=
    ⟨affine i, H.y₀ i, (H.regular_product i).of_mul_right, hy i⟩
  have hK : IsEffectiveCartierDivisor K := by
    change IsEffectiveCartierDivisor ((I * J') ^ 2)
    rw [pow_two]
    have h := isEffectiveCartierDivisor_mul I J' hI hJ
    exact isEffectiveCartierDivisor_mul _ _ h h
  refine ⟨fun i j s hs => (C j).twistedBranch_lift (E j) (g.preimage_mono inf_le_right) s hs,
    fun i j s hs => (C j).twistedBranch_lift (B j) (g.preimage_mono inf_le_right) s hs,
    fun i u hu => ?_⟩
  let s := ((C i).poleCoord le_rfl).symm (-(u^2))
  have hs : (C i).poleCoord le_rfl s = -(u^2) := (C i).poleCoord le_rfl |>.apply_symm_apply _
  have hmem := (C i).quotient_coordinate_mem (E i) (B i) hK hI hJ s hu
  rw [hs, Ideal.neg_mem_iff] at hmem
  have hj : (I ⊔ J').ideal ⟨g ⁻¹ᵁ V i, affine i⟩ =
      Ideal.span ({H.x₀ i, H.y₀ i} : Set Γ(S, g ⁻¹ᵁ V i)) := by
    change I.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ ⊔ J'.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = _
    rw [hx i, hy i, ← Ideal.span_union, Set.singleton_union]
  have hsquare : u^2 ∈ (I ⊔ J').ideal ⟨g ⁻¹ᵁ V i, affine i⟩ := by
    rw [hj]
    exact hmem
  rw [← hj]
  exact hrad i (Ideal.mem_radical_iff.mpr ⟨2, hsquare⟩)

end Atlas

namespace Stage

variable {S T : Scheme.{u}} {J : Type u} {g : S ⟶ T}
    {V : J → T.Opens} {r m : ℕ} {H : Atlas g V r} (P : Stage H m)

theorem branchChartsOfProduct (hm : 0 < m) (I J' : S.IdealSheafData)
    (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, I.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, J'.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i})
    (hI : IsEffectiveCartierDivisor I) (hJ : IsEffectiveCartierDivisor J')
    (hrad : ∀ i, ((I ⊔ J').ideal ⟨g ⁻¹ᵁ V i, affine i⟩).IsRadical) :
    BranchCharts (P.poleFrameOfProduct hm I J' 2 affine hx hy)
      (twistedBranchInclusion (divisorSheaf ((I * J')^2)) I)
      (twistedBranchInclusion (divisorSheaf ((I * J')^2)) J') :=
  H.branchChartsOfProduct I J' affine hx hy (P.special_product_transition hm) hI hJ hrad

end Stage

end HartshorneC.Ratios

namespace HartshorneC.LabelledSurface

open HartshorneC.Configuration HartshorneC.Ratios

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)
    {T : Scheme} {J : Type} {g : projectiveHypersurface q ⟶ T}
    {V : J → T.Opens} {r m : ℕ} {H : Atlas g V r} (P : Stage H m)

theorem branchCharts (hm : 0 < m) (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, F.leftIdeal.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, F.rightIdeal.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i}) :
    BranchCharts (P.poleFrameOfProduct hm F.leftIdeal F.rightIdeal 2 affine hx hy)
      (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal)
      (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal) :=
  P.branchChartsOfProduct hm F.leftIdeal F.rightIdeal affine hx hy F.leftIdeal_cartier
    F.rightIdeal_cartier (fun i => F.sumIdeal_affine_isRadical ⟨_, affine i⟩)

end HartshorneC.LabelledSurface
