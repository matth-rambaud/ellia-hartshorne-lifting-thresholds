module

public import HartshorneC.IncidenceCartierNodes
public import HartshorneC.NodeDuality
public import StacksFrontier.AlgebraicGeometry.AmpleWire.UnitStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeCanonicalSection
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors

namespace HartshorneC.BranchSheaf

universe u

variable {X : Scheme.{u}} (p : X)

/-- Identify the two module structures on the same presheaf stalk. -/
def stalkFunctorPresheafIso (L : X.Modules) :
    (stalkFunctor X p).obj L ≅ ModuleCat.of (X.presheaf.stalk p) (L.presheaf.stalk p) :=
  (Stacks.PullbackTensorIso.stalkRestrictEquiv (Z := X.toRingedSpace) (z := p) L).toModuleIso

@[simp] theorem stalkFunctorPresheafIso_hom_apply (L : X.Modules) (z : (stalkFunctor X p).obj L) :
    (stalkFunctorPresheafIso p L).hom z = z := rfl

def structureSheafStalkFrame :
    (stalkFunctor X p).obj X.unitModule ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p) :=
  stalkFunctorPresheafIso p X.unitModule ≪≫ (Stacks.Ample.unitStalkEquiv X p).toModuleIso

abbrev idealBranchModule (I : X.IdealSheafData) : X.Modules := negativeTwist' I

abbrev idealBranchInclusion (I : X.IdealSheafData) : idealBranchModule I ⟶ X.unitModule :=
  idealInclusion I

theorem idealBranchInclusion_mono (I : X.IdealSheafData) : Mono (idealBranchInclusion I) := by
  have : Mono (idealInclusion I) := inferInstance
  exact this

theorem idealBranchInclusion_stalk_germ (I : X.IdealSheafData)
    {U : X.Opens} (hp : p ∈ U) (t : (idealBranchModule I).val.obj (op U)) :
    ((stalkFunctor X p).map (idealBranchInclusion I) ≫ (structureSheafStalkFrame p).hom)
        ((idealBranchModule I).presheaf.germ U p hp t) =
      (X.presheaf.germ U p hp).hom (idealInclusionValue I U t) := by
  change Stacks.Ample.unitStalkEquiv X p
    (PresheafOfModules.stalkMapL p (idealBranchInclusion I).val
      ((idealBranchModule I).presheaf.germ U p hp t)) = _
  have h := PresheafOfModules.stalkMapL_germ p (idealBranchInclusion I).val U hp t
  exact (congrArg (Stacks.Ample.unitStalkEquiv X p) h).trans
    (Stacks.Ample.unitStalkFun_germ X p U hp _)

/-- The ideal-module inclusion on a stalk has image the geometric ideal
of the same closed subscheme at that point. -/
theorem idealBranchInclusion_stalk_range (I : X.IdealSheafData) :
    LinearMap.range
      ((stalkFunctor X p).map (idealBranchInclusion I) ≫ (structureSheafStalkFrame p).hom).hom =
      IdealSheafData.stalk I p := by
  let j := (stalkFunctor X p).map (idealBranchInclusion I) ≫ (structureSheafStalkFrame p).hom
  change LinearMap.range j.hom = IdealSheafData.stalk I p
  apply le_antisymm
  · intro y hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨U, hp, t, ht⟩ := (idealBranchModule I).presheaf.exists_germ_eq z
    obtain ⟨V, hV, hpV, hVU⟩ := exists_isAffineOpen_mem_and_subset hp
    let V' : X.affineOpens := ⟨V, hV⟩
    let s := (idealBranchModule I).presheaf.map (homOfLE hVU).op t
    have hs : (idealBranchModule I).presheaf.germ V p hpV s = z :=
      (TopCat.Presheaf.germ_res_apply (idealBranchModule I).presheaf (homOfLE hVU) p hpV t).trans ht
    rw [← hs]
    change (j ((idealBranchModule I).presheaf.germ V p hpV s)) ∈ _
    rw [show j ((idealBranchModule I).presheaf.germ V p hpV s) = _ from
      idealBranchInclusion_stalk_germ p I hpV s, IdealSheafData.stalk_eq_map_germ _ _ V' hpV]
    exact Ideal.mem_map_of_mem _
      ((mem_ideal_iff_exists_idealInclusionValue I V' _).mpr ⟨s, rfl⟩)
  · obtain ⟨V, hpV⟩ := exists_affineOpens_mem p
    rw [IdealSheafData.stalk_eq_map_germ _ _ V hpV, Ideal.map_le_iff_le_comap]
    intro r hr
    obtain ⟨t, ht⟩ := (mem_ideal_iff_exists_idealInclusionValue I V r).mp hr
    refine ⟨(idealBranchModule I).presheaf.germ V.val p hpV t, ?_⟩
    exact (idealBranchInclusion_stalk_germ p I hpV t).trans
      (congrArg (X.presheaf.germ V.val p hpV).hom ht)

/-- For a chosen regular local generator, a frame in which the inclusion
of the ideal module is exactly multiplication by that generator. -/
theorem exists_idealBranchStalk_frame (I : X.IdealSheafData) (a : X.presheaf.stalk p)
    (ha : IsRegular a) (hgen : IdealSheafData.stalk I p = Ideal.span {a}) :
    ∃ e : (stalkFunctor X p).obj (idealBranchModule I) ≅
      ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p),
      (stalkFunctor X p).map (idealBranchInclusion I) ≫ (structureSheafStalkFrame p).hom =
        e.hom ≫ koszulCoefficient a := by
  let R := X.presheaf.stalk p
  let G := stalkFunctor X p
  let φ := G.map (idealBranchInclusion I) ≫ (structureSheafStalkFrame p).hom
  have : Mono (idealBranchInclusion I) := idealBranchInclusion_mono I
  have : Mono (G.map (idealBranchInclusion I)) :=
    preserves_mono_of_preservesLimit (stalkFunctor X p) _
  have : Mono φ := inferInstanceAs
    (Mono (G.map (idealBranchInclusion I) ≫ (structureSheafStalkFrame p).hom))
  have hφ : Function.Injective φ := (ModuleCat.mono_iff_injective φ).mp inferInstance
  have hr : LinearMap.range φ.hom = Ideal.span {a} :=
    (idealBranchInclusion_stalk_range p I).trans hgen
  have hm : a ∈ LinearMap.range φ.hom := hr.symm ▸ Ideal.mem_span_singleton_self a
  obtain ⟨v, hv⟩ := hm
  let l := LinearMap.toSpanSingleton R (G.obj (idealBranchModule I)) v
  have hl (r : R) : φ (l r) = r * a := by
    change φ.hom (r • v) = _
    rw [map_smul]
    exact congrArg (r * ·) hv
  have hlbij : Function.Bijective l := by
    constructor
    · intro r s hs
      exact ha.right (by simpa only [hl] using congrArg (fun t => φ t) hs)
    · intro z
      have hz : φ z ∈ Ideal.span {a} := hr ▸ (show φ z ∈ LinearMap.range φ.hom from ⟨z, rfl⟩)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz
      exact ⟨r, hφ ((hl r).trans ((mul_comm r a).trans hr.symm))⟩
  let E := LinearEquiv.ofBijective l hlbij
  refine ⟨E.symm.toModuleIso, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change φ z = a * E.symm z
  exact (congrArg (fun v => φ v) (E.apply_symm_apply z).symm).trans
    ((hl (E.symm z)).trans (mul_comm _ _))

end HartshorneC.BranchSheaf
