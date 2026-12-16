module

public import HartshorneC.WittCoverAssemble
public import HartshorneC.WittCoverRatioKernel
public import HartshorneC.WittCoverRowReduction
public import HartshorneC.WittCoverTangent

/-! Local image kernels agree if the normalized coordinate differences over their
overlap come from a tangent section of the special fibre. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Thickenings Stacks.AlgebraicGeometry.ProjEulerSequence
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false

section NativeRestriction

variable {T C Y : Scheme.{u}} (e : C ⟶ T) {i : C ⟶ Y} (hi : IsThickening i)

/-- The restriction to a lifted overlap maps into every ambient open containing that overlap. -/
theorem nativeRestrictedLiftedChartMap_preimage_of_le {U W D : T.Opens} {A : Y.Opens}
    (hA : A = liftedSourceOpen e hi W) {f : (liftedSourceOpen e hi U).toScheme ⟶ T}
    (hf : liftedChartReduction e hi U ≫ f = (e ⁻¹ᵁ U).ι ≫ e)
    (hAU : A ≤ liftedSourceOpen e hi U) (hWU : W ≤ U) (hWD : W ≤ D) :
    (⊤ : A.toScheme.Opens) ≤ (Y.homOfLE hAU ≫ f) ⁻¹ᵁ D := by
  subst A
  exact (liftedChartMap_preimage_eq_top_of_le e hi (restrictLiftedChartMap e hi f hWU)
    (restrictLiftedChartMap_reduces e hi f hf hWU) hWD).ge

end NativeRestriction

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {C Y : Scheme.{u}} (j : C ⟶ wittProjectiveSpace k)
  {p : Y ⟶ Spec (.of (FirstWitt k))} {i : C ⟶ Y}
  (hp : IsPullback i (j ≫ wittProjectiveStructure k) p
    (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))

local notation "T" => wittProjectiveSpace (FirstWitt k)
local notation "ρ" => wittProjectiveMap (wittTwoReduction k)
local notation "j₀" => j ≫ wittProjectiveStructure k
local notation "pT" => wittProjectiveStructure (FirstWitt k)
local notation "e" => j ≫ ρ
set_option quotPrecheck false in
local notation "hi" => (isFirstOrderThickening_witt_fibre _ hp).isThickening
local notation "Yₒ" U => liftedSourceOpen e hi U

private theorem witt_chartMapOnSections_reduce_native {W V : (T).Opens}
    (f : (Yₒ W).toScheme ⟶ T)
    (hf : liftedChartReduction e hi W ≫ f = (e ⁻¹ᵁ W).ι ≫ e) (hWV : W ≤ V) :
    (i.app (Yₒ W)).hom.comp (chartMapOnSections f V
      (liftedChartMap_preimage_eq_top_of_le e hi f hf hWV).ge) =
        ((e).appLE V (i ⁻¹ᵁ Yₒ W)
          ((preimage_liftedSourceOpen e hi W).le.trans ((e).preimage_mono hWV))).hom := by
  let h := (preimage_liftedSourceOpen e hi W).ge
  have hh := homOfLE_isIso_of_eq h (preimage_liftedSourceOpen e hi W).symm
  let r := C.presheaf.map (homOfLE h).op
  let : IsIso r := Functor.map_isIso _ _
  have hr := ConcreteCategory.bijective_of_isIso r
  have hc := chartMapOnSections_reduce ρ j hi f hf hWV
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appLE j ρ] at hc
  ext x
  apply hr.injective
  change liftedChartRingReduction ρ j hi W
      (chartMapOnSections f V (liftedChartMap_preimage_eq_top_of_le e hi f hf hWV).ge x) =
    r.hom (((e).appLE V (i ⁻¹ᵁ Yₒ W)
      ((preimage_liftedSourceOpen e hi W).le.trans ((e).preimage_mono hWV))).hom x)
  exact (DFunLike.congr_fun hc x).trans
    ((ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (e) _
      (homOfLE h).op) x).symm)

private theorem witt_chartMapOnSections_reduce_ratio {W : (T).Opens} {a : Fin 4}
    (f : (Yₒ W).toScheme ⟶ T)
    (hf : liftedChartReduction e hi W ≫ f = (e ⁻¹ᵁ W).ι ≫ e)
    (hWD : W ≤ wittCoordinateOpen (FirstWitt k) a) (l : Fin 4) :
    (i.app (Yₒ W)).hom (chartMapOnSections f (wittCoordinateOpen (FirstWitt k) a)
      (liftedChartMap_preimage_eq_top_of_le e hi f hf hWD).ge (chartFracSection (FirstWitt k) 3 a l)) =
        pullbackRatio j a (native_liftedSourceOpen_le_wittCoordinateOpen j hi hWD) l := by
  have he := DFunLike.congr_fun (witt_chartMapOnSections_reduce_native j hp f hf hWD)
    (chartFracSection (FirstWitt k) 3 a l)
  have hc := Scheme.Hom.appLE_comp_appLE j ρ (wittCoordinateOpen (FirstWitt k) a)
    (wittCoordinateOpen k a) (i ⁻¹ᵁ Yₒ W)
    (wittProjectiveMap_preimage_coordinateOpen (wittTwoReduction k) a).ge
    (native_liftedSourceOpen_le_wittCoordinateOpen j hi hWD)
  exact he.trans ((ConcreteCategory.congr_hom hc.symm _).trans
    (congrArg (j.appLE _ _ _).hom (wittProjectiveMap_appLE_chartFrac (wittTwoReduction k) a l)))

/-- The pullback ratio on a restricted lifted chart reduces to the original ratio on the
native special-fibre overlap. -/
theorem nativeRestrictedLiftedChartMap_reduce_ratio
    {U W : (T).Opens} {A : Y.Opens} {a : Fin 4}
    (hA : A = Yₒ W) (hAU : A ≤ Yₒ U) (hWU : W ≤ U)
    (hWD : W ≤ wittCoordinateOpen (FirstWitt k) a)
    (f : (Yₒ U).toScheme ⟶ T)
    (hf : liftedChartReduction e hi U ≫ f = (e ⁻¹ᵁ U).ι ≫ e)
    (l : Fin 4) :
    (i.app A).hom (chartMapOnSections (Y.homOfLE hAU ≫ f) (wittCoordinateOpen (FirstWitt k) a)
      (nativeRestrictedLiftedChartMap_preimage_of_le e hi hA hf hAU hWU hWD)
      (chartFracSection (FirstWitt k) 3 a l)) =
        pullbackRatio j a (by
          rw [hA]
          exact native_liftedSourceOpen_le_wittCoordinateOpen j hi hWD) l := by
  subst A
  exact witt_chartMapOnSections_reduce_ratio j hp (restrictLiftedChartMap e hi f hWU)
    (restrictLiftedChartMap_reduces e hi f hf hWU) hWD l

private theorem witt_chartMapOnSections_reduce_coefficient {W : (T).Opens} {a : Fin 4}
    (f : (Yₒ W).toScheme ⟶ T)
    (hf : liftedChartReduction e hi W ≫ f = (e ⁻¹ᵁ W).ι ≫ e)
    (hWD : W ≤ wittCoordinateOpen (FirstWitt k) a) (r : FirstWitt k) :
    ∃ c : Γ(Spec (.of k), ⊤), (i.app (Yₒ W)).hom
      (chartMapOnSections f (wittCoordinateOpen (FirstWitt k) a)
        (liftedChartMap_preimage_eq_top_of_le e hi f hf hWD).ge
        (wittChartEquiv (FirstWitt k) a (MvPolynomial.C r))) =
      ((j₀).appLE ⊤ (i ⁻¹ᵁ Yₒ W) le_top).hom c := by
  let D := wittCoordinateOpen (FirstWitt k) a
  let B := i ⁻¹ᵁ Yₒ W
  have hB : B ≤ e ⁻¹ᵁ D :=
    (preimage_liftedSourceOpen e hi W).le.trans ((e).preimage_mono hWD)
  let r' := (Scheme.ΓSpecIso (.of (FirstWitt k))).inv.hom r
  let redS := Spec.map (CommRingCat.ofHom (wittTwoReduction k))
  refine ⟨redS.appTop r', ?_⟩
  have he := DFunLike.congr_fun (witt_chartMapOnSections_reduce_native j hp f hf hWD)
    (wittChartEquiv (FirstWitt k) a (MvPolynomial.C r))
  refine he.trans ?_
  rw [wittChartEquiv_C]
  have eq : e ≫ pT = j₀ ≫ redS := by
    rw [Category.assoc, (isPullback_wittProjectiveMap (wittTwoReduction k)).w, ← Category.assoc]
  have hc : (pT).appLE ⊤ D le_top ≫ (e).appLE D B hB =
      redS.appTop ≫ (j₀).appLE ⊤ B le_top := by
    rw [Scheme.Hom.appLE_comp_appLE, Stacks.TwistPullbackPinned.appLE_congr_hom eq _ _ _ le_top,
      Scheme.Hom.comp_appLE]
    rfl
  exact ConcreteCategory.congr_hom hc r'

private theorem witt_chartMapOnSections_coefficients_agree {W : (T).Opens} {a : Fin 4}
    (f g : (Yₒ W).toScheme ⟶ T)
    (hf : liftedChartReduction e hi W ≫ f = (e ⁻¹ᵁ W).ι ≫ e)
    (hg : liftedChartReduction e hi W ≫ g = (e ⁻¹ᵁ W).ι ≫ e)
    (hWD : W ≤ wittCoordinateOpen (FirstWitt k) a)
    (hbasef : f ≫ pT = (Yₒ W).ι ≫ p) (hbaseg : g ≫ pT = (Yₒ W).ι ≫ p)
    (r : FirstWitt k) :
    chartMapOnSections f (wittCoordinateOpen (FirstWitt k) a)
        (liftedChartMap_preimage_eq_top_of_le e hi f hf hWD).ge
        (wittChartEquiv (FirstWitt k) a (MvPolynomial.C r)) =
      chartMapOnSections g (wittCoordinateOpen (FirstWitt k) a)
        (liftedChartMap_preimage_eq_top_of_le e hi g hg hWD).ge
        (wittChartEquiv (FirstWitt k) a (MvPolynomial.C r)) := by
  rw [wittChartEquiv_C]
  exact (DFunLike.congr_fun (chartMapOnSections_over pT p f _ hbasef) _).trans
    (DFunLike.congr_fun (chartMapOnSections_over pT p g _ hbaseg) _).symm

variable [IsClosedImmersion j]

/-- Compatibility of lifted kernels on the overlap from the native source tangent
derivation and the normalized coordinate differences. -/
theorem ideal_maps_eq_of_witt_overlap_ratio_difference
    {U V W : (T).affineOpens} {A : Y.Opens} {a : Fin 4}
    (hA : A = Yₒ W.val) (hWU : W.val ≤ U.val) (hWV : W.val ≤ V.val)
    (hAU : A ≤ Yₒ U.val) (hAV : A ≤ Yₒ V.val)
    (hWD : W.val ≤ wittCoordinateOpen (FirstWitt k) a)
    (f : (Yₒ U.val).toScheme ⟶ T) (g : (Yₒ V.val).toScheme ⟶ T)
    (hf : liftedChartReduction e hi U.val ≫ f = (e ⁻¹ᵁ U.val).ι ≫ e)
    (hg : liftedChartReduction e hi V.val ≫ g = (e ⁻¹ᵁ V.val).ι ≫ e)
    (hbasef : f ≫ pT = (Yₒ U.val).ι ≫ p) (hbaseg : g ≫ pT = (Yₒ V.val).ι ≫ p)
    (τ : Γ(dualSheaf (Scheme.Hom.relativeDifferentials (j₀)), i ⁻¹ᵁ A))
    (hr : ExactReductionByTwo (i.app A).hom) (hs : Function.Surjective (i.app A).hom)
    (hX : let hfD := nativeRestrictedLiftedChartMap_preimage_of_le e hi hA hf hAU hWU hWD
      let hgD := nativeRestrictedLiftedChartMap_preimage_of_le e hi hA hg hAV hWV hWD
      let D := wittCoordinateOpen (FirstWitt k) a
      let hA₀ : i ⁻¹ᵁ A ≤ j ⁻¹ᵁ wittCoordinateOpen k a := by
        rw [hA]
        exact native_liftedSourceOpen_le_wittCoordinateOpen j hi hWD
      ∀ l, chartMapOnSections (Y.homOfLE hAU ≫ f) D hfD (chartFracSection (FirstWitt k) 3 a l) -
          chartMapOnSections (Y.homOfLE hAV ≫ g) D hgD (chartFracSection (FirstWitt k) 3 a l) =
        twiceLift hr hs (sourceTangentDerivation (j₀) τ (pullbackRatio j a hA₀ l))) :
    (f.ker.ideal U).map ((T).presheaf.map (homOfLE hWU).op).hom =
      (g.ker.ideal V).map ((T).presheaf.map (homOfLE hWV).op).hom := by
  subst A
  let ff := restrictLiftedChartMap e hi f hWU
  let gg := restrictLiftedChartMap e hi g hWV
  have hfr := restrictLiftedChartMap_reduces e hi f hf hWU
  have hgr := restrictLiftedChartMap_reduces e hi g hg hWV
  let D : (T).affineOpens := ⟨wittCoordinateOpen (FirstWitt k) a,
    wittCoordinateOpen_isAffine (FirstWitt k) a⟩
  have hfb : ff ≫ pT = (Yₒ W.val).ι ≫ p := by
    change (Y.homOfLE (liftedSourceOpen_mono e hi hWU) ≫ f) ≫ pT = _
    rw [Category.assoc, hbasef, Scheme.homOfLE_ι_assoc]
  have hgb : gg ≫ pT = (Yₒ W.val).ι ≫ p := by
    change (Y.homOfLE (liftedSourceOpen_mono e hi hWV) ≫ g) ≫ pT = _
    rw [Category.assoc, hbaseg, Scheme.homOfLE_ι_assoc]
  apply ideal_maps_eq_of_restricted_ker_eq e hi hWU hWV (D := D) hWD f g hf hg
  apply ker_eq_of_chart_ratio_difference hr hs a _ _ (sourceTangentDerivation (j₀) τ)
    (sourceTangentDerivation_one (j₀) τ) (sourceTangentDerivation_mul (j₀) τ)
  · exact witt_chartMapOnSections_coefficients_agree j hp ff gg hfr hgr hWD hfb hgb
  · intro r
    obtain ⟨c, hc⟩ := witt_chartMapOnSections_reduce_coefficient j hp gg hgr hWD r
    change sourceTangentDerivation (j₀) τ ((i.app _).hom
      (chartMapOnSections gg D.val _ (wittChartEquiv (FirstWitt k) a (MvPolynomial.C r)))) = 0
    rw [hc]
    exact sourceTangentDerivation_appLE (j₀) τ le_top c
  · intro l
    have hc := witt_chartMapOnSections_reduce_ratio j hp gg hgr hWD l
    exact (hX l).trans (congrArg (twiceLift hr hs)
      (congrArg (sourceTangentDerivation (j₀) τ) hc.symm))

#print axioms nativeRestrictedLiftedChartMap_reduce_ratio
#print axioms ideal_maps_eq_of_witt_overlap_ratio_difference

end HartshorneC.WittCurve
