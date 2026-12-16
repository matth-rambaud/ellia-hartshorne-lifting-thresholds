module

public import HartshorneC.WittCoverRowRestriction
public import HartshorneC.WittCoverSpecialization

/-! A lifted coordinate row with the prescribed reduction ratios specializes to the
original embedding on its chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Thickenings Stacks.AlgebraicGeometry.ProjEulerSequence

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {C Y : Scheme.{u}} (j : C ⟶ wittProjectiveSpace k)
  {p : Y ⟶ Spec (.of (FirstWitt k))} {i : C ⟶ Y}

local notation "T" => wittProjectiveSpace (FirstWitt k)
local notation "ρ" => wittProjectiveMap (wittTwoReduction k)
local notation "p₀" => j ≫ wittProjectiveStructure k
local notation "pT" => wittProjectiveStructure (FirstWitt k)
local notation "e" => j ≫ ρ

omit [CharP k 2] [PerfectRing k 2] in
/-- The special-fibre preimage of a lifted chart lies in the same standard coordinate
chart over the residue field. -/
theorem native_liftedSourceOpen_le_wittCoordinateOpen
    (hi : IsThickening i) {U : (T).Opens} {a : Fin 4} (hU : U ≤ wittCoordinateOpen (FirstWitt k) a) :
    i ⁻¹ᵁ liftedSourceOpen e hi U ≤ j ⁻¹ᵁ wittCoordinateOpen k a := by
  rw [preimage_liftedSourceOpen, ← wittProjectiveMap_preimage_coordinateOpen (wittTwoReduction k) a,
    ← Scheme.Hom.comp_preimage]
  exact (e).preimage_mono hU

/-- A row of lifted coordinates specializes to the given projective morphism if its
reduced coordinates satisfy the ratio equations in the chart of an invertible pivot. -/
theorem projectiveMapOfChartRow_reduces_of_ratio
    (hp : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    {U : (T).Opens} {a : Fin 4} (hU : U ≤ wittCoordinateOpen (FirstWitt k) a)
    (c : let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
      Fin 4 → Γ(Y, liftedSourceOpen e hi U))
    (hu : IsUnit (c a))
    (hrow : let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
      let A := liftedSourceOpen e hi U
      ∀ l, (i.app A).hom (c l) = (i.app A).hom (c a) *
        pullbackRatio j a (native_liftedSourceOpen_le_wittCoordinateOpen j hi hU) l) :
    let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
    liftedChartReduction e hi U ≫ projectiveMapOfChartRow p c hu = (e ⁻¹ᵁ U).ι ≫ e := by
  let hi := (isFirstOrderThickening_witt_fibre _ hp).isThickening
  let A := liftedSourceOpen e hi U
  let B := e ⁻¹ᵁ U
  let s := liftedChartReduction e hi U
  let f := projectiveMapOfChartRow p c hu
  let D := wittCoordinateOpen (FirstWitt k) a
  let D₀ := wittCoordinateOpen k a
  have hD₀ : D₀ ≤ ρ ⁻¹ᵁ D := (wittProjectiveMap_preimage_coordinateOpen (wittTwoReduction k) a).ge
  have hB : B ≤ e ⁻¹ᵁ D := (e).preimage_mono hU
  have hB₀ : B ≤ j ⁻¹ᵁ D₀ :=
    hB.trans (j.preimage_mono (wittProjectiveMap_preimage_coordinateOpen (wittTwoReduction k) a).le)
  have hι : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := B.ι_preimage_self.ge
  have hf : (⊤ : A.toScheme.Opens) ≤ f ⁻¹ᵁ D := by
    change ⊤ ≤ (projectiveMapOfCoordinateRow (A.ι ≫ p) (fun l => A.topIso.inv.hom (c l))
      (hu.map A.topIso.inv.hom)) ⁻¹ᵁ wittCoordinateOpen (FirstWitt k) a
    rw [projectiveMapOfCoordinateRow_preimage_chart, Scheme.basicOpen_of_isUnit A.toScheme (hu.map A.topIso.inv.hom)]
  have hs : (⊤ : B.toScheme.Opens) ≤ (s ≫ f) ⁻¹ᵁ D :=
    s.preimage_mono hf
  have hb : (⊤ : B.toScheme.Opens) ≤ (B.ι ≫ e) ⁻¹ᵁ D :=
    hι.trans (B.ι.preimage_mono hB)
  have hbase : s ≫ f ≫ pT = (B.ι ≫ e) ≫ pT := by
    rw [projectiveMapOfChartRow_comp_structure, ← Category.assoc s, liftedChartReduction_comp_ι,
      Category.assoc, hp.w, Category.assoc, Category.assoc, Category.assoc,
      (isPullback_wittProjectiveMap (wittTwoReduction k)).w]
  apply eq_of_wittChartRatio_eq a hs hb (by rw [Category.assoc]; exact hbase)
  intro l
  let t := chartFracSection (FirstWitt k) 3 a l
  let r := chartMapOnSections f D hf
  have hr : r t * c a = c l := by
    have hh := projectiveMapOfCoordinateRow_ratio_mul (A.ι ≫ p)
      (fun m => A.topIso.inv.hom (c m)) (hu.map A.topIso.inv.hom) a l hf
    have hz : A.toScheme.presheaf.map (homOfLE (le_top : (⊤ : A.toScheme.Opens) ≤ ⊤)).op =
        𝟙 _ := by
      rw [show (homOfLE (le_top : (⊤ : A.toScheme.Opens) ≤ ⊤)).op =
        𝟙 (op (⊤ : A.toScheme.Opens)) from Subsingleton.elim _ _]
      exact A.toScheme.presheaf.map_id _
    rw [hz, CommRingCat.hom_id, RingHom.id_apply, RingHom.id_apply] at hh
    have hh' := congrArg A.topIso.hom.hom hh
    simp only [map_mul, ← ConcreteCategory.comp_apply, Iso.inv_hom_id,
      ConcreteCategory.id_apply] at hh'
    exact hh'
  let r₀ := (i.app A).hom
  let r₁ := (C.presheaf.map (homOfLE (preimage_liftedSourceOpen e hi U).ge).op).hom
  have hratio : r₀ (r t) =
      pullbackRatio j a (native_liftedSourceOpen_le_wittCoordinateOpen j hi hU) l := by
    have hh := congrArg r₀ hr
    rw [map_mul, hrow l, mul_comm (r₀ (c a))] at hh
    exact (hu.map r₀).mul_right_cancel hh
  have hsval : (s ≫ f).appLE D ⊤ hs t =
      B.topIso.inv.hom (r₁ (r₀ (r t))) := by
    have hh := Scheme.Hom.appLE_comp_appLE s f D ⊤ ⊤ hf le_top
    have ht : s.appLE ⊤ ⊤ (show (⊤ : B.toScheme.Opens) ≤ s ⁻¹ᵁ ⊤ from le_top) =
        s.appTop := Scheme.Hom.appLE_eq_app s
    rw [ht] at hh
    have hr' := liftedChartReduction_topIso_appTop e hi U
    have hcomp : (s ≫ f).appLE D ⊤ hs ≫ B.topIso.hom =
        (f.appLE D ⊤ hf ≫ A.topIso.hom) ≫ i.appLE A B (preimage_liftedSourceOpen e hi U).ge := by
      rw [← hh, ← hr']
      change (f.appLE D ⊤ hf ≫ s.appTop) ≫ B.topIso.hom =
        (f.appLE D ⊤ hf ≫ A.topIso.hom) ≫ A.topIso.inv ≫ s.appTop ≫ B.topIso.hom
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hv := ConcreteCategory.congr_hom hcomp t
    change B.topIso.hom.hom ((s ≫ f).appLE D ⊤ hs t) = r₁ (r₀ (r t)) at hv
    exact (B.topIso.commRingCatIsoToRingEquiv.injective (hv.trans
      (B.topIso.commRingCatIsoToRingEquiv.apply_symm_apply _).symm))
  have hbval : (B.ι ≫ e).appLE D ⊤ hb t =
      B.topIso.inv.hom (pullbackRatio j a hB₀ l) := by
    have hh : (B.ι ≫ e).appLE D ⊤ hb =
        ((ρ).appLE D D₀ hD₀ ≫ j.appLE D₀ B hB₀) ≫ B.topIso.inv := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact (Stacks.TwistPullbackPinned.appLE_comp_topIso_inv e B D hB).symm
    exact (ConcreteCategory.congr_hom hh t).trans
      (congrArg (fun x => B.topIso.inv.hom (j.appLE D₀ B hB₀ x))
        (wittProjectiveMap_appLE_chartFrac (wittTwoReduction k) a l))
  have hrestr : r₁ (pullbackRatio j a
      (native_liftedSourceOpen_le_wittCoordinateOpen j hi hU) l) = pullbackRatio j a hB₀ l :=
    ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_map j (native_liftedSourceOpen_le_wittCoordinateOpen j hi hU)
        (homOfLE (preimage_liftedSourceOpen e hi U).ge).op) (chartFracSection k 3 a l)
  rw [hsval, hbval, hratio, hrestr]

#print axioms projectiveMapOfChartRow_reduces_of_ratio

end HartshorneC.WittCurve
