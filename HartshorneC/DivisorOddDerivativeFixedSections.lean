module

public import HartshorneC.DivisorOddDerivativeSquareSections
public import HartshorneC.DivisorOddBertiniSeparate

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing MonoidalCategory
open Stacks.Ample Stacks.Divisors Stacks.Bertini Stacks.ImmersionEvaluationSurjective
open Stacks.InvertibleStalk Stacks.VeryAmpleFixedTwist
open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct
open scoped Stacks.ModuleStalk

namespace HartshorneC

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

/-- If a map of line bundles carries a frame section to another frame at a
point, the image of any section has the same coordinate in those frames. -/
theorem stalkCoord_app_of_nonvanishing
    {X : Scheme} {M L : X.Modules} [IsInvertibleModule X M] [IsInvertibleModule X L]
    (ϕ : M ⟶ L) {x : X} {t : Γ(M, ⊤)}
    (ht : x ∈ nonvanishingLocus M t)
    (ht' : x ∈ nonvanishingLocus L (ϕ.app ⊤ t)) (s : Γ(M, ⊤)) :
    stalkCoord L ht' (ϕ.app ⊤ s) = stalkCoord M ht s := by
  refine stalkCoord_eq_of_smul_Γgerm _ ?_
  rw [← Stacks.ModuleStalk.mapFun_Γgerm, ← Stacks.ModuleStalk.mapFun_Γgerm,
    ← Stacks.ModuleStalk.mapFun_smul, stalkCoord_smul_Γgerm]

/-- At a closed point where the multiplier is nonzero, products of sections
of the tensor square of an immersive line bundle with the multiplier
realize all second jets in any nonvanishing frame. -/
theorem exists_complete_second_jets_tensor_square_mul
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (M H L : X.Modules)
    [IsInvertibleModule X M] [IsInvertibleModule X H] [IsInvertibleModule X L]
    (hM : FamilyImmersion f M)
    (e : Scheme.Modules.tensorObj M M ⊗ H ≅ L)
    (x : X) (hx : IsClosed ({x} : Set X))
    (a : Γ(H, ⊤))
    (hanv : x ∈ nonvanishingLocus H a)
    (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) :
    ∀ w : X.presheaf.stalk x, ∃ s₀ : Γ(Scheme.Modules.tensorObj M M, ⊤),
        stalkCoord L ht ((mulRight _ (unitOfSection H a) ≫ e.hom).app ⊤ s₀) - w
          ∈ maximalIdeal (X.presheaf.stalk x) ^ 3 := by
  let N := Scheme.Modules.tensorObj M M
  have : IsInvertibleModule X N := Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules X M M
  have hM' := hM
  obtain ⟨m, sm, hsm, _⟩ := hM'
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks sm hsm x
  let t₁ := sm i
  have ht₁ : x ∈ nonvanishingLocus M t₁ := hi
  let t₂ : Γ(N, ⊤) :=
    Stacks.SheafOfModules.tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op ⊤) M M t₁ t₁
  have ht₂ : x ∈ nonvanishingLocus N t₂ := mem_nonvanishingLocus_tensorSectionsAt ht₁ ht₁
  let ϕ := mulRight N (unitOfSection H a) ≫ e.hom
  let t₃ : Γ(L, ⊤) := ϕ.app ⊤ t₂
  have ht₃ : x ∈ nonvanishingLocus L t₃ := by
    change x ∈ nonvanishingLocus L (e.hom.app ⊤ ((mulRight N (unitOfSection H a)).app ⊤ t₂))
    rw [nonvanishingLocus_congr]
    have h := nonvanishingLocus_unitMul (unitOfSection N t₂) (unitOfSection H a)
    rw [globalSection_unitMul, globalSection_unitOfSection, globalSection_unitOfSection] at h
    change x ∈ nonvanishingLocus (N ⊗ H) (mulSec N (unitOfSection H a) t₂)
    rw [h]
    exact ⟨ht₂, hanv⟩
  let c := stalkCoord L ht₃ t
  have hc : IsUnit c := (mem_nonvanishingLocus_iff_isUnit_stalkCoord ht₃ t).mp ht
  intro w
  obtain ⟨s₀,hs₀⟩ := exists_complete_second_jets_tensor_square f M hM x hx t₁ ht₁ (w * c)
  let s : Γ(L, ⊤) := ϕ.app ⊤ s₀
  refine ⟨s₀, ?_⟩
  change stalkCoord L ht s - w ∈ _
  have hs : stalkCoord L ht₃ s = stalkCoord N ht₂ s₀ :=
    stalkCoord_app_of_nonvanishing ϕ ht₂ ht₃ s₀
  have hchange : stalkCoord L ht₃ s = stalkCoord L ht s * c := by
    apply stalkCoord_eq_of_smul_Γgerm
    rw [mul_smul, stalkCoord_smul_Γgerm ht₃, stalkCoord_smul_Γgerm ht]
  have hmul : (stalkCoord L ht s - w) * c ∈ maximalIdeal (X.presheaf.stalk x) ^ 3 := by
    rw [sub_mul, ← hchange, hs]
    exact hs₀
  obtain ⟨q,hq⟩ := hc
  rw [← hq] at hmul
  have h := (maximalIdeal (X.presheaf.stalk x) ^ 3).mul_mem_right (↑q⁻¹) hmul
  rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h

/-- The nonvanishing locus of the product of two global sections, viewed
through an isomorphism of line bundles. -/
theorem nonvanishingLocus_mulRight_iso
    {X : Scheme} (M H L : X.Modules)
    [IsInvertibleModule X M] [IsInvertibleModule X H] [IsInvertibleModule X L]
    (e : M ⊗ H ≅ L) (s : Γ(M, ⊤)) (a : Γ(H, ⊤)) :
    nonvanishingLocus L ((mulRight M (unitOfSection H a) ≫ e.hom).app ⊤ s) =
      nonvanishingLocus M s ∩ nonvanishingLocus H a := by
  change nonvanishingLocus L (e.hom.app ⊤ ((mulRight M (unitOfSection H a)).app ⊤ s)) = _
  rw [nonvanishingLocus_congr]
  have h := nonvanishingLocus_unitMul (unitOfSection M s) (unitOfSection H a)
  rw [globalSection_unitMul, globalSection_unitOfSection, globalSection_unitOfSection] at h
  exact h

/-- All sufficiently high powers admit second-jet separation at any closed
point away from a closed point where the section must vanish. The degree
bound is independent of both points. -/
theorem exists_eventually_complete_second_jets_vanishing_at_closedPoint
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [IsProper f]
    (H : X.Modules) [IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      let L := tensorPowModule X H n
      ∀ (x₀ x : X), IsClosed ({x₀} : Set X) → IsClosed ({x} : Set X) → x₀ ≠ x →
      ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (w : X.presheaf.stalk x),
        ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
          stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3 := by
  let hA := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨d, -, hd⟩ := exists_eventually_familyImmersion_tensorPowModule f H hA inferInstance
  refine ⟨d + d + d, fun n hn x₀ x hx₀ hx hne t ht w => ?_⟩
  let L := tensorPowModule X H n
  let M := tensorPowModule X H d
  let K := tensorPowModule X H (n - (d+d))
  have hK : FamilyImmersion f K := hd _ (by omega)
  have hvery := Stacks.AmpleRelativeFiniteType.isRelativelyVeryAmple_of_hasImmersionTwistOver
    (Stacks.SymGraded.hasFreeBundleTwistOne (Spec (.of k))) f K
    (hasImmersionTwistOver_of_familyImmersion f K
      (Stacks.AmpleImmersionReduction.twistPullback f) hK)
  obtain ⟨a, ha₀, ha⟩ := exists_globalSection_vanishing_at_rationalPoint f K hvery
    x₀ (fun _ : Unit => x) (isRationalPoint_of_isClosed k f x₀ hx₀) (fun _ => hne)
  let e : Scheme.Modules.tensorObj M M ⊗ K ≅ L :=
    ((Stacks.AmplePullbackPart1.tensorIsoTensorModules X M M).symm ⊗ᵢ Iso.refl K) ≪≫
      (Stacks.AmpleEventualGeneration.tensorPowAdd (rfl : d + d = d + d) ⊗ᵢ Iso.refl K) ≪≫
      Stacks.AmpleEventualGeneration.tensorPowAdd
        (by omega : d + d + (n - (d+d)) = n)
  obtain ⟨s₀, hjet⟩ := exists_complete_second_jets_tensor_square_mul
    f M K L (hd d le_rfl) e x hx a (ha ()) t ht w
  refine ⟨_, ?_, hjet⟩
  rw [nonvanishingLocus_mulRight_iso]
  exact fun h => ha₀ h.2

/-- High powers of an ample line bundle realize every second jet off a fixed
closed subscheme, in any frame. The section can be required to have the same
restriction as a given section on that subscheme. -/
theorem exists_eventually_complete_second_jets_restrict_eq
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [IsProper f]
    (B : X.IdealSheafData) (H : X.Modules) [IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      let L := tensorPowModule X H n
      ∀ (x : X), IsClosed ({x} : Set X) → x ∉ B.support →
      ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (s₀ : Γ(L, ⊤))
        (w : X.presheaf.stalk x), ∃ s : Γ(L, ⊤),
          pullbackGlobalSections B.subschemeι L s =
            pullbackGlobalSections B.subschemeι L s₀ ∧
          stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3 := by
  let hA := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨d, -, hd⟩ := exists_eventually_familyImmersion_tensorPowModule f H hA inferInstance
  obtain ⟨r, hr⟩ := exists_twist_vanishingSections_nonvanishing_off_support f B H hA
  refine ⟨d + d + r, fun n hn x hx hxB t ht s₀ w => ?_⟩
  let L := tensorPowModule X H n
  let M := tensorPowModule X H d
  let K := tensorPowModule X H (n - (d+d))
  obtain ⟨a, ha, hanv⟩ := hr _ (by omega : r ≤ n - (d+d)) x hxB
  let e : Scheme.Modules.tensorObj M M ⊗ K ≅ L :=
    ((Stacks.AmplePullbackPart1.tensorIsoTensorModules X M M).symm ⊗ᵢ Iso.refl K) ≪≫
      (Stacks.AmpleEventualGeneration.tensorPowAdd (rfl : d + d = d + d) ⊗ᵢ Iso.refl K) ≪≫
      Stacks.AmpleEventualGeneration.tensorPowAdd
        (by omega : d + d + (n - (d+d)) = n)
  obtain ⟨b, hjet⟩ := exists_complete_second_jets_tensor_square_mul
    f M K L (hd d le_rfl) e x hx a hanv t ht (w - stalkCoord L ht s₀)
  let s := (mulRight _ (unitOfSection K a) ≫ e.hom).app ⊤ b
  have hs : pullbackGlobalSections B.subschemeι L s = 0 :=
    pullbackGlobalSections_mulRight_eq_zero B.subschemeι e b a ha
  refine ⟨s₀ + s, ?_, ?_⟩
  · rw [map_add, hs, add_zero]
  · rw [← show stalkCoord L ht s - (w - stalkCoord L ht s₀) =
        stalkCoord L ht (s₀ + s) - w by
        rw [stalkCoord_add]
        abel]
    exact hjet

/-- On high ample powers, a prescribed restriction on the fixed closed
subscheme and any second jet at a closed point outside its support can be
realized simultaneously. -/
theorem exists_eventually_complete_second_jets_prescribed
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [HasExt.{0} X.Modules]
    (B : X.IdealSheafData) (H : X.Modules) [IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := tensorPowModule X H (n : ℤ)
      ∀ (x : X), IsClosed ({x} : Set X) → x ∉ B.support →
      ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t)
        (b : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤))
        (w : X.presheaf.stalk x), ∃ s : Γ(L, ⊤),
          pullbackGlobalSections B.subschemeι L s = b ∧
          stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3 := by
  obtain ⟨N, hN⟩ := exists_eventually_complete_second_jets_restrict_eq f B H hH
  obtain ⟨N', hN'⟩ := exists_surjective_pullbackGlobalSections_twist
    f B.subschemeι (Stacks.Ample.unitModule X) H hH 1 Nat.one_pos
  refine ⟨max N.toNat N', fun n hn x hx hxB t ht b w => ?_⟩
  let L := tensorPowModule X H (n : ℤ)
  let A := Stacks.AlgebraicGeometry.HyperplaneTwistSequence.twistModule
    X H (Stacks.Ample.unitModule X) ((1 * n : ℕ) : ℤ)
  let e : A ≅ L :=
    (Stacks.AmplePullbackPart1.tensorIsoTensorModules X (Stacks.Ample.unitModule X) _).symm ≪≫
      (unitModuleIsoTensorUnit X ⊗ᵢ Iso.refl _) ≪≫
      λ_ _ ≪≫ eqToIso (by rw [one_mul])
  let eb := (Scheme.Modules.pullback B.subschemeι).mapIso e
  obtain ⟨s₀, hs₀⟩ := hN' n ((le_max_right _ _).trans hn) (eb.inv.app ⊤ b)
  have he : pullbackGlobalSections B.subschemeι L (e.hom.app ⊤ s₀) = b := by
    rw [Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality, hs₀]
    change eb.hom.app ⊤ (eb.inv.app ⊤ b) = b
    change (eb.inv ≫ eb.hom).app ⊤ b = b
    rw [eb.inv_hom_id]
    rfl
  have hnZ : N ≤ (n : ℤ) := by
    have := (le_max_left N.toNat N').trans hn
    omega
  obtain ⟨s, hs, hjet⟩ := hN n hnZ x hx hxB t ht (e.hom.app ⊤ s₀) w
  exact ⟨s, hs.trans he, hjet⟩

#print axioms exists_eventually_complete_second_jets_prescribed
#print axioms exists_eventually_complete_second_jets_restrict_eq

#print axioms exists_complete_second_jets_tensor_square_mul
#print axioms exists_eventually_complete_second_jets_vanishing_at_closedPoint

end HartshorneC
