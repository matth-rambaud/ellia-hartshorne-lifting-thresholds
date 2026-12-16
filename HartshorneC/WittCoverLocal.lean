module

public import HartshorneC.WittCover
public import HartshorneC.DivisorWittFirstOrderMaps
public import StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Consumers
public import StacksFrontier.AlgebraicGeometry.Scheme.OpensTopIsoNaturality

/-! The restriction of a chart map and of its special-fibre comparison. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Thickenings

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false

variable {T C Y : Scheme.{u}} (e : C ⟶ T) {i : C ⟶ Y} (hi : IsThickening i)

set_option quotPrecheck false in
local notation "Cₒ" U => e ⁻¹ᵁ U
local notation "Yₒ" U => liftedSourceOpen e hi U

/-- The special-fibre inclusion restricted to the source of an ambient affine chart. -/
def liftedChartReduction (U : T.Opens) : (Cₒ U).toScheme ⟶ (Yₒ U).toScheme :=
  i.resLE (Yₒ U) (Cₒ U) (preimage_liftedSourceOpen e hi U).ge

@[reassoc] theorem liftedChartReduction_comp_ι (U : T.Opens) :
    liftedChartReduction e hi U ≫ (Yₒ U).ι = (Cₒ U).ι ≫ i :=
  i.resLE_comp_ι (preimage_liftedSourceOpen e hi U).ge

theorem liftedChartReduction_surjective (U : T.Opens) :
    Function.Surjective (liftedChartReduction e hi U : (Cₒ U).toScheme → (Yₒ U).toScheme) := by
  intro y
  obtain ⟨x, hx⟩ := hi.2 ((Yₒ U).ι y)
  have hxU : x ∈ Cₒ U := by
    rw [← preimage_liftedSourceOpen e hi U]
    change i x ∈ Yₒ U
    exact hx ▸ y.property
  refine ⟨⟨x, hxU⟩, (Yₒ U).ι.isOpenEmbedding.injective ?_⟩
  have he := congrArg (fun f : (Cₒ U).toScheme ⟶ Y => f ⟨x, hxU⟩)
    (liftedChartReduction_comp_ι e hi U)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at he
  exact he.trans hx

theorem liftedChartReduction_topIso_appTop (U : T.Opens) :
    (Yₒ U).topIso.inv ≫ (liftedChartReduction e hi U).appTop ≫ (Cₒ U).topIso.hom =
      i.appLE (Yₒ U) (Cₒ U) (preimage_liftedSourceOpen e hi U).ge := by
  have h := Stacks.ProjGlobalSectionsAppTop.topIso_inv_resLE_appTop i
    (preimage_liftedSourceOpen e hi U).ge
  change (Yₒ U).topIso.inv ≫ (liftedChartReduction e hi U).appTop =
    _ ≫ (Cₒ U).topIso.inv at h
  rw [reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

/-- Pullback on sections, reading the global sections of the source open in the ambient
scheme's own presheaf. -/
def chartMapOnSections {A : Y.Opens} (f : A.toScheme ⟶ T) (W : T.Opens)
    (hW : (⊤ : A.toScheme.Opens) ≤ f ⁻¹ᵁ W) : Γ(T, W) →+* Γ(Y, A) :=
  (f.appLE W ⊤ hW ≫ A.topIso.hom).hom

/-- The pullback of a target open along a lifted chart map is determined by the special
fibre, since the special-fibre inclusion is surjective on points. -/
theorem liftedChartMap_preimage {U : T.Opens} (f : (Yₒ U).toScheme ⟶ T)
    (hf : liftedChartReduction e hi U ≫ f = (Cₒ U).ι ≫ e) (V : T.Opens) :
    f ⁻¹ᵁ V = (Yₒ U).ι ⁻¹ᵁ Yₒ V := by
  ext y
  obtain ⟨x, rfl⟩ := liftedChartReduction_surjective e hi U y
  change f (liftedChartReduction e hi U x) ∈ V ↔
    (Yₒ U).ι (liftedChartReduction e hi U x) ∈ Yₒ V
  have h₁ := congrArg (fun k : (Cₒ U).toScheme ⟶ T => k x) hf
  have h₂ := congrArg (fun k : (Cₒ U).toScheme ⟶ Y => k x)
    (liftedChartReduction_comp_ι e hi U)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₁ h₂
  rw [h₁, h₂]
  change ((Cₒ U).ι x) ∈ (Cₒ V) ↔ ((Cₒ U).ι x) ∈ i ⁻¹ᵁ (Yₒ V)
  rw [preimage_liftedSourceOpen]

theorem liftedChartMap_preimage_self {U : T.Opens} (f : (Yₒ U).toScheme ⟶ T)
    (hf : liftedChartReduction e hi U ≫ f = (Cₒ U).ι ≫ e) :
    f ⁻¹ᵁ U = ⊤ := by
  rw [liftedChartMap_preimage e hi f hf, Scheme.Opens.ι_preimage_self]

/-- Restricting the source of a morphism to the preimage of a target affine open preserves the
kernel ideal on that affine open. -/
theorem ker_precomp_open_eq_of_le_range {X X' : Scheme.{u}} (f : X ⟶ T) (g : X' ⟶ X)
    [IsOpenImmersion g] [QuasiCompact f] [QuasiCompact (g ≫ f)] (W : T.affineOpens)
    (h : f ⁻¹ᵁ W.val ≤ g.opensRange) : (g ≫ f).ker.ideal W = f.ker.ideal W := by
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply, Scheme.Hom.comp_app, CommRingCat.hom_comp]
  have hi := g.isIso_app _ h
  ext x
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  rw [← map_zero (g.app (f ⁻¹ᵁ W.val)).hom]
  exact (ConcreteCategory.bijective_of_isIso (g.app (f ⁻¹ᵁ W.val))).injective.eq_iff

/-- If the entire chart source maps into an affine open, its usual kernel ideal on that
open is the kernel of the pullback on sections. -/
theorem ker_chartMapOnSections {A : Y.Opens} (f : A.toScheme ⟶ T) [QuasiCompact f]
    (W : T.affineOpens) (hW : f ⁻¹ᵁ W.val = ⊤) :
    RingHom.ker (chartMapOnSections f W.val hW.ge) = f.ker.ideal W := by
  rw [f.ker_apply W]
  unfold chartMapOnSections
  rw [Scheme.Hom.appLE, Category.assoc, CommRingCat.hom_comp]
  have he : IsIso (A.toScheme.presheaf.map (homOfLE hW.ge).op ≫ A.topIso.hom) := by
    have hh : IsIso ((homOfLE hW.ge : (⊤ : A.toScheme.Opens) ⟶ f ⁻¹ᵁ W.val).op) := by
      have := homOfLE_isIso_of_eq hW.ge hW.symm
      infer_instance
    infer_instance
  ext x
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  let g := A.toScheme.presheaf.map (homOfLE hW.ge).op ≫ A.topIso.hom
  change g.hom ((f.app W.val).hom x) = 0 ↔ (f.app W.val).hom x = 0
  rw [← map_zero g.hom, (ConcreteCategory.bijective_of_isIso g).injective.eq_iff]

/-- Restrict a lifted chart map to the source lying above a smaller ambient open. -/
def restrictLiftedChartMap {U V : T.Opens} (f : (Yₒ U).toScheme ⟶ T) (h : V ≤ U) :
    (Yₒ V).toScheme ⟶ T :=
  Y.homOfLE (liftedSourceOpen_mono e hi h) ≫ f

theorem restrictLiftedChartMap_reduces {U V : T.Opens} (f : (Yₒ U).toScheme ⟶ T)
    (hf : liftedChartReduction e hi U ≫ f = (Cₒ U).ι ≫ e) (h : V ≤ U) :
    liftedChartReduction e hi V ≫ restrictLiftedChartMap e hi f h = (Cₒ V).ι ≫ e := by
  have he : liftedChartReduction e hi V ≫ Y.homOfLE (liftedSourceOpen_mono e hi h) =
      C.homOfLE (e.preimage_mono h) ≫ liftedChartReduction e hi U := by
    rw [← cancel_mono (Yₒ U).ι, Category.assoc, Scheme.homOfLE_ι,
      liftedChartReduction_comp_ι, Category.assoc, liftedChartReduction_comp_ι,
      Scheme.homOfLE_ι_assoc]
  rw [restrictLiftedChartMap, ← Category.assoc, he, Category.assoc, hf, Scheme.homOfLE_ι_assoc]

theorem liftedChartMap_preimage_eq_top_of_le {U V : T.Opens} (f : (Yₒ U).toScheme ⟶ T)
    (hf : liftedChartReduction e hi U ≫ f = (Cₒ U).ι ≫ e) (h : U ≤ V) :
    f ⁻¹ᵁ V = ⊤ := by
  refine top_unique ?_
  rw [← liftedChartMap_preimage_self e hi f hf]
  exact f.preimage_mono h

/-- Kernel equality on a coordinate chart containing the overlap gives compatibility of the
two original image ideals on the overlap. -/
theorem ideal_maps_eq_of_restricted_ker_eq [IsClosedImmersion e] [QuasiSeparatedSpace T]
    {U V W D : T.affineOpens} (hWU : W.val ≤ U.val) (hWV : W.val ≤ V.val) (hWD : W.val ≤ D.val)
    (f : (Yₒ U.val).toScheme ⟶ T) (g : (Yₒ V.val).toScheme ⟶ T)
    (hf : liftedChartReduction e hi U.val ≫ f = (Cₒ U.val).ι ≫ e)
    (hg : liftedChartReduction e hi V.val ≫ g = (Cₒ V.val).ι ≫ e)
    (hker : RingHom.ker (chartMapOnSections (restrictLiftedChartMap e hi f hWU) D.val
        (liftedChartMap_preimage_eq_top_of_le e hi _ (restrictLiftedChartMap_reduces e hi f hf hWU) hWD).ge) =
      RingHom.ker (chartMapOnSections (restrictLiftedChartMap e hi g hWV) D.val
        (liftedChartMap_preimage_eq_top_of_le e hi _ (restrictLiftedChartMap_reduces e hi g hg hWV) hWD).ge)) :
    (f.ker.ideal U).map (T.presheaf.map (homOfLE hWU).op).hom =
      (g.ker.ideal V).map (T.presheaf.map (homOfLE hWV).op).hom := by
  let : IsAffine (Yₒ U.val).toScheme := liftedSourceOpen_isAffine e hi U.property
  let : IsAffine (Yₒ V.val).toScheme := liftedSourceOpen_isAffine e hi V.property
  let : IsAffine (Yₒ W.val).toScheme := liftedSourceOpen_isAffine e hi W.property
  let ff := restrictLiftedChartMap e hi f hWU
  let gg := restrictLiftedChartMap e hi g hWV
  have hfD := liftedChartMap_preimage_eq_top_of_le e hi ff
    (restrictLiftedChartMap_reduces e hi f hf hWU) hWD
  have hgD := liftedChartMap_preimage_eq_top_of_le e hi gg
    (restrictLiftedChartMap_reduces e hi g hg hWV) hWD
  have he : ff.ker.ideal W = gg.ker.ideal W := by
    rw [← ff.ker.map_ideal hWD, ← gg.ker.map_ideal hWD]
    exact congrArg (Ideal.map (T.presheaf.map (homOfLE hWD).op).hom)
      ((ker_chartMapOnSections ff D hfD).symm.trans (hker.trans (ker_chartMapOnSections gg D hgD)))
  calc
    (f.ker.ideal U).map (T.presheaf.map (homOfLE hWU).op).hom = f.ker.ideal W :=
      f.ker.map_ideal (U := W) (V := U) hWU
    _ = ff.ker.ideal W := by
      symm
      apply ker_precomp_open_eq_of_le_range
      rw [Scheme.opensRange_homOfLE, liftedChartMap_preimage e hi f hf]
    _ = gg.ker.ideal W := he
    _ = g.ker.ideal W := by
      apply ker_precomp_open_eq_of_le_range
      rw [Scheme.opensRange_homOfLE, liftedChartMap_preimage e hi g hg]
    _ = (g.ker.ideal V).map (T.presheaf.map (homOfLE hWV).op).hom :=
      (g.ker.map_ideal (U := W) (V := V) hWV).symm

#print axioms liftedChartMap_preimage
#print axioms ker_chartMapOnSections
#print axioms ideal_maps_eq_of_restricted_ker_eq

end HartshorneC.WittCurve
