module

public import HartshorneC.IncidenceCartierFrameTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.TwistSectionMinimality
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafSum
public import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Strict
public import StacksFrontier.Topology.Sheaves.Modules.StalkAcyclic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Divisors

namespace HartshorneC.BranchSheaf

universe u

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- If the stalks of a product ideal are the intersections of the two
stalk ideals, the pullback of their inclusions is the product ideal module. -/
def idealBranchPullbackIsoProduct (I J : X.IdealSheafData)
    (h : ∀ x : X, IdealSheafData.stalk (I * J) x =
      IdealSheafData.stalk I x ⊓ IdealSheafData.stalk J x) :
    pullback (idealBranchInclusion I) (idealBranchInclusion J) ≅ idealBranchModule (I * J) := by
  let a := idealBranchInclusion I
  let b := idealBranchInclusion J
  let ab := idealBranchInclusion (I * J)
  have hleft : I * J ≤ I := by
    intro U
    simpa only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] using
      (Ideal.mul_le_left : I.ideal U * J.ideal U ≤ I.ideal U)
  have hright : I * J ≤ J := by
    intro U
    simpa only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] using
      (Ideal.mul_le_right : I.ideal U * J.ideal U ≤ J.ideal U)
  let l : idealBranchModule (I * J) ⟶ idealBranchModule I := negativeTwistMap hleft
  let r : idealBranchModule (I * J) ⟶ idealBranchModule J := negativeTwistMap hright
  have hl : l ≫ a = ab := negativeTwistMap_idealInclusion hleft
  have hr : r ≫ b = ab := negativeTwistMap_idealInclusion hright
  let f : idealBranchModule (I * J) ⟶ pullback a b := pullback.lift l r (hl.trans hr.symm)
  have hf : f ≫ pullback.fst a b ≫ a = ab := by
    change pullback.lift l r _ ≫ pullback.fst a b ≫ a = ab
    rw [pullback.lift_fst_assoc, hl]
  have hi : IsIso f := by
    refine (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap
      (O := X.ringCatSheaf) f).mpr fun x => ?_
    let F := stalkFunctor X x
    let E := (structureSheafStalkFrame x).hom
    let j := F.map (pullback.fst a b ≫ a) ≫ E
    have hfa : F.map f ≫ j = F.map ab ≫ E := by
      change F.map f ≫ F.map (pullback.fst a b ≫ a) ≫ E = F.map ab ≫ E
      rw [← F.map_comp_assoc, hf]
    have : Mono a := idealBranchInclusion_mono I
    have : Mono b := idealBranchInclusion_mono J
    have : Mono (pullback.fst a b ≫ a) := inferInstance
    have : Mono (F.map (pullback.fst a b ≫ a)) :=
      preserves_mono_of_preservesLimit F _
    have hj : Function.Injective j := ModuleCat.mono_iff_injective j |>.mp inferInstance
    have : Mono ab := idealBranchInclusion_mono (I * J)
    have : Mono (F.map ab) := preserves_mono_of_preservesLimit F _
    have hab : Function.Injective (F.map ab ≫ E) :=
      ModuleCat.mono_iff_injective (F.map ab ≫ E) |>.mp inferInstance
    change Function.Bijective (F.map f)
    constructor
    · intro s t st
      apply hab
      rw [← hfa]
      exact congrArg j st
    · intro t
      have ht₁ : j t ∈ IdealSheafData.stalk I x := by
        have h₁ : j = F.map (pullback.fst a b) ≫ F.map a ≫ E := by
          simp [j]
        rw [h₁, ← idealBranchInclusion_stalk_range x I]
        exact ⟨F.map (pullback.fst a b) t, rfl⟩
      have ht₂ : j t ∈ IdealSheafData.stalk J x := by
        have h₂ : j = F.map (pullback.snd a b) ≫ F.map b ≫ E := by
          change F.map (pullback.fst a b ≫ a) ≫ E = _
          rw [pullback.condition, F.map_comp, Category.assoc]
        rw [h₂, ← idealBranchInclusion_stalk_range x J]
        exact ⟨F.map (pullback.snd a b) t, rfl⟩
      have ht : j t ∈ IdealSheafData.stalk (I * J) x := by
        rw [h]
        exact ⟨ht₁, ht₂⟩
      rw [← idealBranchInclusion_stalk_range x (I * J)] at ht
      obtain ⟨s, hs⟩ := ht
      exact ⟨s, hj ((congrArg (fun φ => φ s) hfa).trans hs)⟩
  exact (asIso f).symm

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring by an invertible module preserves the intersection of the
two ideal inclusions. -/
def twistedBranchPullbackIsoProduct (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M]
    (I J : X.IdealSheafData)
    (h : ∀ x : X, IdealSheafData.stalk (I * J) x =
      IdealSheafData.stalk I x ⊓ IdealSheafData.stalk J x) :
    pullback (twistedBranchInclusion M I) (twistedBranchInclusion M J) ≅
      twistedBranchModule M (I * J) := by
  let : MonoidalCategory X.Modules :=
    Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
  let L := tensorLeft M
  have : L.IsEquivalence := AlgebraicGeometry.isEquivalence_tensorLeft X M
  let μ := branchTensorUnitIso M
  have eq (K : X.IdealSheafData) :
      L.map (idealBranchInclusion K) ≫ μ.hom = twistedBranchInclusion M K := by
    change ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj M).map
      (idealBranchInclusion K) ≫ μ.hom = _
    let T : X.Modules ⥤ X.Modules ⥤ X.Modules :=
      Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf
    have hid : (T.map (𝟙 M)).app (idealBranchModule K) = 𝟙 _ :=
      congrArg (fun f => f.app (idealBranchModule K)) (T.map_id M)
    rw [twistedBranchInclusion, SheafOfModules.TensorStalkMaps.tensorHom, hid, Category.id_comp]
  let a := idealBranchInclusion I
  let b := idealBranchInclusion J
  have hp := (IsPullback.of_hasPullback a b).map L
  have hp' : IsPullback (L.map (pullback.fst a b)) (L.map (pullback.snd a b))
      (twistedBranchInclusion M I) (twistedBranchInclusion M J) :=
    hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) μ
      (by simp) (by simp) (by simpa only [Iso.refl_hom, Category.id_comp] using eq I)
      (by simpa only [Iso.refl_hom, Category.id_comp] using eq J)
  exact hp'.isoPullback.symm ≪≫ L.mapIso (idealBranchPullbackIsoProduct I J h)

/-- In the doubled-union twist the common part is the positive twist of
the union. -/
def twistedBranchPullbackIsoInvertibleSheaf (I J : X.IdealSheafData)
    (hI : IsEffectiveCartierDivisor I) (hJ : IsEffectiveCartierDivisor J)
    (h : ∀ x : X, IdealSheafData.stalk (I * J) x =
      IdealSheafData.stalk I x ⊓ IdealSheafData.stalk J x) :
    pullback (twistedBranchInclusion (invertibleSheaf ((I * J)^2)) I)
      (twistedBranchInclusion (invertibleSheaf ((I * J)^2)) J) ≅
      invertibleSheaf (I * J) := by
  let D := I * J
  have : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_mul _ _ hI hJ
  have : IsEffectiveCartierDivisor (D ^ 2) := by
    rw [pow_two]
    exact isEffectiveCartierDivisor_mul _ _ inferInstance inferInstance
  let L := invertibleSheaf D
  let N := negativeTwist D
  let e : Stacks.RelativeVeryAmple.tensorModules X L L ≅ invertibleSheaf (D ^ 2) :=
    invertibleSheafSumIso D D ≪≫ eqToIso (congrArg invertibleSheaf (pow_two D).symm)
  exact twistedBranchPullbackIsoProduct _ I J h ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso X e.symm (Iso.refl N) ≪≫
    Stacks.TensorSheafSpellingIso.tensorModulesAssociator X L L N ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl L) (invertibleSheafPairing D) ≪≫
    Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor X L

#print axioms idealBranchPullbackIsoProduct
#print axioms twistedBranchPullbackIsoInvertibleSheaf

end HartshorneC.BranchSheaf
