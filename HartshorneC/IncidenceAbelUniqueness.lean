module

public import HartshorneC.IncidenceAbelSectionLift
public import StacksFrontier.AlgebraicGeometry.TwoAffineCech.NormalizedSection

/-!
# Uniqueness of divisor zero schemes over an affine base

An invertible module with fibre dimensions `(1, 0)` has its global sections freely generated
by any section that is nonzero on every fibre.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor)
open Stacks.FibreCohomology (fibreCohomology)
open Stacks.TwoAffineCech
open scoped TensorProduct

namespace HartshorneC.IncidenceAbel

universe u

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))
  (U : Cover.{u} → Y.Opens) (hU : (⊤ : Y.Opens) = ⨆ i, U i)
  (hUaff : ∀ i, IsAffineOpen (U i))
  (L : Y.Modules) [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]

private theorem pullbackGlobalSections_fibreMap_ne_zero (s : Γ(L, ⊤)) (p : PrimeSpectrum A)
    (hs : pullbackGlobalSections (f.fiberι (specPoint p)) L s ≠ 0) :
    pullbackGlobalSections (fibreMap f p) L s ≠ 0 := by
  let r := Spec.map (Scheme.Spec.residueFieldIso (.of A) (specPoint p)).hom
  have hr : r ≫ (Spec (.of A)).fromSpecResidueField (specPoint p) =
      Spec.map (CommRingCat.ofHom (residueMap p)) := (specMap_residueMap p).symm
  have : IsIso r := by
    change IsIso (Spec.map (Scheme.Spec.residueFieldIso (.of A) (specPoint p)).hom)
    infer_instance
  let m : fibre f p ⟶ f.fiber (specPoint p) := pullback.map _ _ _ _ (𝟙 Y) r (𝟙 _)
    (by simp) (by simpa only [Category.comp_id] using hr.symm)
  have : IsIso m := pullback.map_isIso _ _ _ _ _ _ _ _ _
  refine Stacks.AbelMap.pullbackGlobalSections_ne_zero_of_comp (f.fiberι (specPoint p)) m
    (fibreMap f p) (𝟙 _) (by
      rw [Category.id_comp]
      exact ((pullback.map_fst f _ f _ (𝟙 Y) r (𝟙 _) _ _).trans
        (Category.comp_id _)).symm) L s ?_
  intro h
  apply hs
  exact (AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_bijective_of_isIso m _).1
    (h.trans (map_zero _).symm)

variable [hNoeth : IsNoetherianRing A] [hProper : IsProper f] [hFlat : Flat f]
  (hH1 : ∀ x : Spec (.of A), Module.finrank ((Spec (.of A)).residueField x)
    (fibreCohomology f L x 1) = 0)
  (hH0 : ∀ x : Spec (.of A), Module.finrank ((Spec (.of A)).residueField x)
    (fibreCohomology f L x 0) = 1)

include hNoeth hProper hFlat hU hUaff hH1 hH0 in
/-- Fibrewise nonvanishing gives a free generator of the module of sections. -/
theorem existsUnique_smul_of_fibreH1_H0 (s : Γ(L, ⊤))
    (hs : ∀ x : Spec (.of A), pullbackGlobalSections (f.fiberι x) L s ≠ 0)
    (t : Γ(L, ⊤)) : ∃! a : A, t = (Stacks.Cech.baseRingHom f ⊤).hom a • s := by
  have : Stacks.Ample.IsInvertibleModule Y L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf
      (structureSheafRing Y.toRingedSpace).property L).2 ‹_›
  have : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : L.IsCoherent := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Y L
  have hflat := Stacks.AbelMap.isFlatOver_of_isInvertibleModule' f L
  have := flat_X f U L hUaff hflat 1
  have hd := Stacks.AbelMap.surjective_cechD_of_fibres' f U hU hUaff L hH1
  have hmodel := hasFiniteProjectiveModel f U L hU hUaff hflat
  obtain ⟨hfinite, hprojective⟩ := hmodel.projective_ker hd
  have hdim (p : PrimeSpectrum A) : Module.finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[A] LinearMap.ker (cechD f U L)) = 1 := by
    rw [(Stacks.TwoTermComplex.baseChangeKerEquiv _ hd p.asIdeal.ResidueField).finrank_eq]
    exact (finrank_cohomologyOverField_zero_eq f U L hU hUaff p).symm.trans
      ((finrank_fibre_eq_fibreCohomology f L p 0).trans (hH0 _))
  have hspan : Submodule.span A {sectionCocycle f U L s} = ⊤ := by
    refine Module.span_singleton_eq_top_of_fibres _ fun p =>
      Module.span_singleton_eq_top_of_finrank_eq_one (hdim p) ?_
    have hp := tmul_ne_zero_of_pullbackGlobalSections_ne_zero (residueMap p) f
      (fibreProj f p) (fibreMap f p) (isPullback_fibre f p) U L hUaff hU s
      (pullbackGlobalSections_fibreMap_ne_zero f L s p (hs (specPoint p)))
    exact fun h => hp (Module.tmul_eq_zero_of_ker (residueMap p) _ p
      (Ideal.ker_algebraMap_residueField p.asIdeal) h)
  have hcoc (a : A) : sectionCocycle f U L ((Stacks.Cech.baseRingHom f ⊤).hom a • s) =
      a • sectionCocycle f U L s :=
    Subtype.ext (Subtype.ext (sectionCochain_smul f U L a s))
  have hinj : Function.Injective (sectionCocycle f U L) := fun x y hxy =>
    sectionCochain_injective U L hU (congrArg (fun z : LinearMap.ker (cechD f U L) =>
      altCochain f U L z.val) hxy)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (hspan.symm ▸ Submodule.mem_top : sectionCocycle f U L t ∈
      Submodule.span A {sectionCocycle f U L s})
  refine ⟨a, hinj (ha.symm.trans (hcoc a).symm), fun b hb => ?_⟩
  exact Module.injective_smul_of_fibres _ hspan hdim
    ((hcoc b).symm.trans ((congrArg (sectionCocycle f U L) hb.symm).trans ha.symm))

/-- Multiplication of a section by a global function puts its zero ideal inside the original one. -/
theorem zeroScheme_smul_le (c : Γ(Y, ⊤)) (s : Γ(L, ⊤)) :
    Stacks.Divisors.zeroScheme Y L (c • s) ≤ Stacks.Divisors.zeroScheme Y L s := by
  refine Scheme.IdealSheafData.le_def.2 fun V => ?_
  change (AlgebraicGeometry.zeroScheme Y L (c • s)).ideal V ≤
    (AlgebraicGeometry.zeroScheme Y L s).ideal V
  rw [zeroScheme_ideal, zeroScheme_ideal, Ideal.span_le]
  rintro a ⟨ℓ, rfl⟩
  let i : (V.val : Y.Opens) ⟶ ⊤ := homOfLE le_top
  let d : Γ(Y, V.val) := (Y.presheaf.map i.op).hom c
  let sv : Γ(L, V.val) := (L.presheaf.map i.op).hom s
  have hsmul : (L.presheaf.map i.op).hom (c • s) = d • sv :=
    PresheafOfModules.map_smul L.val i.op c s
  change ℓ ((L.presheaf.map i.op).hom (c • s)) ∈ _
  rw [hsmul, ℓ.map_smul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨ℓ, rfl⟩)

include hNoeth hProper hFlat hU hUaff hH1 hH0 in
/-- Two sections that are nonzero on every fibre cut out the same closed subscheme. -/
theorem zeroScheme_eq_of_fibreH1_H0 (s t : Γ(L, ⊤))
    (hs : ∀ x : Spec (.of A), pullbackGlobalSections (f.fiberι x) L s ≠ 0)
    (ht : ∀ x : Spec (.of A), pullbackGlobalSections (f.fiberι x) L t ≠ 0) :
    Stacks.Divisors.zeroScheme Y L s = Stacks.Divisors.zeroScheme Y L t := by
  obtain ⟨a, ha, -⟩ := existsUnique_smul_of_fibreH1_H0 f U hU hUaff L hH1 hH0 s hs t
  obtain ⟨b, hb, -⟩ := existsUnique_smul_of_fibreH1_H0 f U hU hUaff L hH1 hH0 t ht s
  exact le_antisymm (hb ▸ zeroScheme_smul_le L _ t) (ha ▸ zeroScheme_smul_le L _ s)

#print axioms existsUnique_smul_of_fibreH1_H0
#print axioms zeroScheme_eq_of_fibreH1_H0

end HartshorneC.IncidenceAbel
