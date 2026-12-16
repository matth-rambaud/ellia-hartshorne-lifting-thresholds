module

public import HartshorneC.WittCoverLocal
public import HartshorneC.WittCoverProjective
public import HartshorneC.WittCoverImage
public import HartshorneC.DivisorWittAffineReduction

/-! The corrected projective chart morphisms give flat local images with the prescribed
fibre. Their compatible kernels determine the projective embedded lift. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Thickenings

namespace HartshorneC.WittCurve

universe u v w

set_option backward.isDefEq.respectTransparency false

section Sections

variable {T T₀ C Y S : Scheme.{u}} (p : T ⟶ S) (q : Y ⟶ S)
  (ρ : T₀ ⟶ T) (j : C ⟶ T₀) {i : C ⟶ Y} (hi : IsThickening i)

local notation "e" => j ≫ ρ
local notation "Yₒ" U => liftedSourceOpen e hi U
set_option quotPrecheck false in
local notation "Cₒ" U => e ⁻¹ᵁ U

/-- The reduction of sections to the preimage of the matching ambient open. -/
def liftedChartRingReduction (U : (T).Opens) : Γ(Y, Yₒ U) →+* Γ(C, Cₒ U) :=
  (i.appLE (Yₒ U) (Cₒ U) (preimage_liftedSourceOpen e hi U).ge).hom

theorem chartMapOnSections_reduce {U V : (T).Opens} (f : (Yₒ U).toScheme ⟶ T)
    (hf : liftedChartReduction e hi U ≫ f = (Cₒ U).ι ≫ e) (hUV : U ≤ V) :
    (liftedChartRingReduction ρ j hi U).comp
      (chartMapOnSections f V (liftedChartMap_preimage_eq_top_of_le e hi f hf hUV).ge) =
        (j.appLE (ρ ⁻¹ᵁ V) (Cₒ U) ((e).preimage_mono hUV)).hom.comp ((ρ).app V).hom := by
  let A := Yₒ U
  let B := Cₒ U
  let s := liftedChartReduction e hi U
  have h₁ : (⊤ : A.toScheme.Opens) ≤ f ⁻¹ᵁ V :=
    (liftedChartMap_preimage_eq_top_of_le e hi f hf hUV).ge
  have h₂ : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := B.ι_preimage_self.ge
  have hr := liftedChartReduction_topIso_appTop e hi U
  have hleft := Scheme.Hom.appLE_comp_appLE s f V ⊤ ⊤ h₁ le_top
  have htop : s.appLE ⊤ ⊤ (show (⊤ : B.toScheme.Opens) ≤ s ⁻¹ᵁ ⊤ from le_top) =
      s.appTop := Scheme.Hom.appLE_eq_app s
  rw [htop] at hleft
  have hright : (ρ.app V ≫ j.appLE (ρ ⁻¹ᵁ V) B ((e).preimage_mono hUV)) ≫ B.topIso.inv =
      (B.ι ≫ e).appLE V ⊤ (h₂.trans (B.ι.preimage_mono ((e).preimage_mono hUV))) := by
    rw [← Scheme.Hom.comp_appLE j ρ]
    exact Stacks.TwistPullbackPinned.appLE_comp_topIso_inv e B V ((e).preimage_mono hUV)

  have hcomp : f.appLE V ⊤ h₁ ≫ A.topIso.hom ≫
      i.appLE A B (preimage_liftedSourceOpen e hi U).ge =
        ρ.app V ≫ j.appLE (ρ ⁻¹ᵁ V) B ((e).preimage_mono hUV) := by
    rw [← hr, Iso.hom_inv_id_assoc, ← Category.assoc, hleft,
      Stacks.TwistPullbackPinned.appLE_congr_hom hf V ⊤ _
        (h₂.trans (B.ι.preimage_mono ((e).preimage_mono hUV))),
      ← hright, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg CommRingCat.Hom.hom ((Category.assoc _ _ _).trans hcomp)

theorem chartMapOnSections_over {A : Y.Opens} (f : A.toScheme ⟶ T) {U : (T).Opens}
    (hU : (⊤ : A.toScheme.Opens) ≤ f ⁻¹ᵁ U) (hf : f ≫ p = A.ι ≫ q) :
    (chartMapOnSections f U hU).comp (p.appLE ⊤ U le_top).hom =
      (q.appLE ⊤ A le_top).hom := by
  unfold chartMapOnSections
  rw [← CommRingCat.hom_comp, ← Category.assoc, Scheme.Hom.appLE_comp_appLE,
    Stacks.TwistPullbackPinned.appLE_congr_hom hf _ _ _ (by simp),
    ← Stacks.TwistPullbackPinned.appLE_comp_topIso_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Reading the reduction through the preimage equality preserves exact reduction by two. -/
theorem liftedChartRingReduction_exact_of_exact_app
    (U : (T).Opens) (h : ExactReductionByTwo (i.app (Yₒ U)).hom)
    (hs : Function.Surjective (i.app (Yₒ U)).hom) :
    ExactReductionByTwo (liftedChartRingReduction ρ j hi U) ∧
      Function.Surjective (liftedChartRingReduction ρ j hi U) := by
  let l := (preimage_liftedSourceOpen e hi U).ge
  have hl := homOfLE_isIso_of_eq l (preimage_liftedSourceOpen e hi U).symm
  let ζ := C.presheaf.map (homOfLE l).op
  let : IsIso ζ := Functor.map_isIso _ _
  let b := ConcreteCategory.bijective_of_isIso ζ
  have he : liftedChartRingReduction ρ j hi U = ζ.hom.comp (i.app (Yₒ U)).hom := rfl
  rw [he]
  refine ⟨⟨fun x => ?_, fun x y => ?_⟩, b.surjective.comp hs⟩
  · rw [RingHom.comp_apply, ← map_zero ζ.hom, b.injective.eq_iff]
    exact h.kernel_eq_doubles x
  · rw [RingHom.comp_apply, RingHom.comp_apply, b.injective.eq_iff]
    exact h.double_eq_iff x y

end Sections

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {C Y : Scheme.{u}} (j : C ⟶ wittProjectiveSpace k) [IsClosedImmersion j]
  {p : Y ⟶ Spec (.of (FirstWitt k))} [Flat p] {i : C ⟶ Y}

local notation "T" => wittProjectiveSpace (FirstWitt k)
local notation "ρ" => wittProjectiveMap (wittTwoReduction k)
local notation "p₀" => j ≫ wittProjectiveStructure k
local notation "pT" => wittProjectiveStructure (FirstWitt k)
local notation "e" => j ≫ ρ

theorem liftedChartRingReduction_exact
    (hp : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    {U : (T).Opens} (hU : IsAffineOpen U) :
    let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
    ExactReductionByTwo (liftedChartRingReduction ρ j hi U) ∧
      Function.Surjective (liftedChartRingReduction ρ j hi U) := by
  let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
  obtain ⟨hexact, hsurj⟩ := exact_reduction_on_affine_witt_fibre hp _
    (liftedSourceOpen_isAffine e hi hU)
  exact liftedChartRingReduction_exact_of_exact_app ρ j hi U hexact hsurj

/-- Assemble the embedded first Witt lift from the corrected local morphisms and their
kernel compatibility. -/
theorem exists_flat_witt_closed_image_of_lifted_charts
    (hp : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    {J : Type v} {K : Type w} [Finite J] [Finite K]
    (U : J → (T).affineOpens) (V : K → (T).affineOpens)
    (hcov : (⨆ a, (Sum.elim U V a).val) = ⊤)
    (hempty : ∀ b, e ⁻¹ᵁ (V b).val = ⊥)
    (f : let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
         ∀ a, (liftedSourceOpen e hi (U a).val).toScheme ⟶ T)
    (hbase : let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
       ∀ a, f a ≫ pT = (liftedSourceOpen e hi (U a).val).ι ≫ p)
    (hred : let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
       ∀ a, liftedChartReduction e hi (U a).val ≫ f a = (e ⁻¹ᵁ (U a).val).ι ≫ e)
    (hcompat : ∀ a b,
      ((f a).ker.ideal (U a)).map ((T).presheaf.map (homOfLE
        (inf_le_left : (U a).val ⊓ (U b).val ≤ (U a).val)).op).hom =
      ((f b).ker.ideal (U b)).map ((T).presheaf.map (homOfLE
        (inf_le_right : (U a).val ⊓ (U b).val ≤ (U b).val)).op).hom) :
    ∃ (Z : Scheme.{u}) (m : Z ⟶ T) (s : C ⟶ Z),
      IsClosedImmersion m ∧ Flat (m ≫ pT) ∧ IsPullback j s ρ m := by
  let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
  let W (a : J) := liftedSourceOpen e hi (U a).val
  have hW (a : J) : IsAffineOpen (W a) := liftedSourceOpen_isAffine e hi (U a).property
  have hpA (A : (T).affineOpens) := exact_reduction_on_affine_witt_fibre
    (isPullback_wittProjectiveMap (wittTwoReduction k)) A.val A.property
  have hfpre (a : J) := liftedChartMap_preimage_self e hi (f a) (hred a)
  let φ (a : J) : Γ(T, (U a).val) →+* Γ(Y, W a) :=
    chartMapOnSections (f a) (U a).val (hfpre a).ge
  have hφ₀ (a : J) (x : Γ(T, (U a).val)) :
      liftedChartRingReduction ρ j hi (U a).val (φ a x) =
        (j.app (ρ ⁻¹ᵁ (U a).val)).hom (((ρ).app (U a).val).hom x) := by
    have hh := DFunLike.congr_fun (chartMapOnSections_reduce ρ j hi (f a) (hred a) le_rfl) x
    have ha : j.appLE (ρ ⁻¹ᵁ (U a).val)
        (e ⁻¹ᵁ (U a).val) le_rfl = j.app (ρ ⁻¹ᵁ (U a).val) :=
      Scheme.Hom.appLE_eq_app j
    rw [ha] at hh
    exact hh
  have hsurj (a : J) : Function.Surjective (φ a) := by
    apply surjective_of_surjective_reduced (liftedChartRingReduction_exact j hp (U a).property).1
    intro x
    obtain ⟨y, rfl⟩ := j.app_surjective _ ((U a).property.preimage ρ) x
    obtain ⟨z, rfl⟩ := (hpA (U a)).2 y
    exact ⟨z, hφ₀ a z⟩
  have hker (a : J) : RingHom.ker (φ a) = (f a).ker.ideal (U a) := by
    let : IsAffine (W a).toScheme := hW a
    exact ker_chartMapOnSections (f a) (U a) (hfpre a)
  refine exists_flat_closed_image_glued_of_split_cover pT ρ j U V hcov hempty
    (fun a => (f a).ker.ideal (U a)) ?_ hcompat ?_ ?_
  · intro A x hx
    have hk := (hpA A).1
    obtain ⟨y, rfl⟩ := (hk.kernel_eq_doubles x).mp hx
    have ht : ((ρ).app A.val).hom 2 = 0 := (hk.kernel_eq_doubles 2).mpr ⟨1, mul_one _ |>.symm⟩
    have he := (hk.double_eq_iff 2 0).mpr (ht.trans (map_zero _).symm)
    refine ⟨2, ?_⟩
    rw [mul_pow, pow_two (2 : Γ(T, A.val)), he, mul_zero, zero_mul]
  · intro a
    rw [← hker a]
    have hfa : ((φ a).comp ((pT).appLE ⊤ (U a).val le_top).hom).Flat := by
      rw [chartMapOnSections_over pT p (f a) (hfpre a).ge (hbase a)]
      exact p.flat_appLE (isAffineOpen_top _) (hW a) le_top
    have hh := hfa.comp (RingHom.Flat.of_bijective
      (f := ((φ a).quotientKerEquivOfSurjective (hsurj a)).symm.toRingHom)
      ((φ a).quotientKerEquivOfSurjective (hsurj a)).symm.bijective)
    rw [← RingHom.comp_assoc, RingHom.quotientKerEquivOfSurjective_symm_comp] at hh
    exact hh
  · intro a
    rw [← hker a, j.ker_apply]
    exact map_ker_eq_ker_of_exact_reductions (φ a) _ _ _ (hpA (U a)).1
      (liftedChartRingReduction_exact j hp (U a).property).1 (hpA (U a)).2 (hsurj a) (hφ₀ a)

#print axioms exists_flat_witt_closed_image_of_lifted_charts

end HartshorneC.WittCurve
