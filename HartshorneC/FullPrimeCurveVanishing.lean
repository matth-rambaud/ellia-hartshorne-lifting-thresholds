module

public import HartshorneC.DivisorCurveForBundleRecovery

/-! Cohomology of the negative ideal of a high Cartier member. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.Duality

namespace HartshorneC.Full

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem subsingleton_ext_unit_negativeTwist_of_dual
    {k : Type} [Field k] {S : Scheme} (p : S ⟶ Spec (.of k)) [IsProper p]
    (hCM : IsCohenMacaulay S) (hequi : TopologicalSpace.Equidimensional S)
    (hdim : topologicalKrullDim S = 2) (C : S.IdealSheafData) [IsEffectiveCartierDivisor C]
    {j j' : ℕ} (hj : j + j' = 2)
    (hv : Subsingleton (Ext.{0} S.unitModule (idealTensor (curveDualizingModule p) (invertibleSheaf C)) j')) :
    Subsingleton (Ext.{0} S.unitModule (negativeTwist C) j) := by
  let W := curveDualizingModule p
  let L : S.Modules := invertibleSheaf C
  let N : S.Modules := negativeTwist C
  let : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property N :=
    stacksIsInvertible_negativeTwist C
  let : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property L :=
    isInvertible_invertibleSheaf C
  let : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp inferInstance
  let : N.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible N
  let pair : N ⊗ L ≅ S.unitModule := invertibleSheafPairing' C
  let t₁ : zExt N W j' ≃+ zExt S.unitModule (W ⊗ L) j' :=
    (AlgebraicGeometry.zExtTensorInvertibleAddEquiv L N W j').trans
      (zExt.congrAddEquiv pair (Iso.refl _) j')
  let t := t₁.trans Ext.homAddEquiv.symm
  have hz : Subsingleton (zExt N W j') := ⟨fun x y => t.injective (hv.elim (t x) (t y))⟩
  let := Scheme.linearOver p
  let dual := dualizingModuleExtEquivOfIsProper p hCM hequi 2 hdim N j
  refine subsingleton_ext_unit_of_serreDual p N j dual.toEquiv ?_
  have he : (2 : ℤ) - (j : ℤ) = (j' : ℤ) := by omega
  change Subsingleton (zExt N W ((2 : ℤ) - (j : ℤ)))
  rwa [he]

/-- The ideal of a sufficiently high Cartier member on a fixed smooth
surface has vanishing cohomology in degrees zero and one. -/
theorem exists_vanishing_negativeTwist_of_highCartierClass
    {k : Type} [Field k] {d : ℕ} (q : grading k d)
    [Nonempty (projectiveHypersurface q)] [SmoothOfRelativeDimension 2 (surfaceMap q)]
    (M : (projectiveHypersurface q).Modules) [Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) M] :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n → ∀ C : (projectiveHypersurface q).IdealSheafData,
      ∀ [IsEffectiveCartierDivisor C],
      (twistedCartierSheaf (projectiveHypersurfaceι q) C (-(n : ℤ)) ≅ M) →
      ∀ j : ℕ, j ≤ 1 → Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule (negativeTwist C) j) := by
  let S := projectiveHypersurface q
  let i := projectiveHypersurfaceι q
  let p := surfaceMap q
  have : Smooth p := SmoothOfRelativeDimension.smooth 2 p
  have hCM : IsCohenMacaulay S := smooth_over_field_CM p
  have hequi : TopologicalSpace.Equidimensional S := smooth_equidimensional 2 p
  have hdim : topologicalKrullDim S = 2 := by simpa using smooth_dimension 2 p
  let W := curveDualizingModule p
  let : W.IsCoherent := (relativeDualizingModule_isCoherent_cohenMacaulay_supp_of_isProper p hCM hequi).1
  have hWM : (idealTensor W M).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible S W M
  obtain ⟨b₁, hb₁⟩ := exists_subsingleton_ext_unit_curveTwist i _ hWM 1 (by decide)
  obtain ⟨b₂, hb₂⟩ := exists_subsingleton_ext_unit_curveTwist i _ hWM 2 (by decide)
  refine ⟨max b₁.toNat b₂.toNat, ?_⟩
  intro n hn C hC e j hj
  have h₁ : b₁ ≤ (n : ℤ) := by have := (le_max_left b₁.toNat b₂.toNat).trans hn; omega
  have h₂ : b₂ ≤ (n : ℤ) := by have := (le_max_right b₁.toNat b₂.toNat).trans hn; omega
  let e' := positiveCartierIso_of_twistedCartierIso i C M (n : ℤ) e
  let t : idealTensor W (invertibleSheaf C) ≅ idealTensor (idealTensor W M) (curveTwist i (n : ℤ)) :=
    whiskerLeftIso W e' ≪≫ (α_ W M (curveTwist i (n : ℤ))).symm
  have hv : ∀ j' : ℕ, 1 ≤ j' → j' ≤ 2 →
      Subsingleton (Ext.{0} S.unitModule (idealTensor W (invertibleSheaf C)) j') := by
    intro j' hl hu
    have hj' : j' = 1 ∨ j' = 2 := by omega
    rcases hj' with rfl | rfl
    · exact subsingleton_ext_of_iso_target S.unitModule t.symm 1 (hb₁ n h₁)
    · exact subsingleton_ext_of_iso_target S.unitModule t.symm 2 (hb₂ n h₂)
  exact subsingleton_ext_unit_negativeTwist_of_dual p hCM hequi hdim C (j' := 2-j)
    (by omega) (hv (2-j) (by omega) (by omega))

#print axioms exists_vanishing_negativeTwist_of_highCartierClass

end HartshorneC.Full
