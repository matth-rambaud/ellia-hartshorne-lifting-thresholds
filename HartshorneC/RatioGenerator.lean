module

public import HartshorneC.RatioInitialization
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionPullback
public import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.ChartFromGenerators
public import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.SectionLocusNonvanishing
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafSum

/-! Generators of an invertible module, including compatible generators
over a principal nilpotent thickening. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Divisors Stacks.AlgebraicGeometry.SectionsBaseChange
open Stacks.Cohomology.Generators

namespace HartshorneC.Ratios

variable {S T : Scheme.{0}} {U V W : T.Opens} {L : T.Modules}

abbrev resL {L : T.Modules} (h : V ≤ U) (s : Γ(L,U)) : Γ(L,V) :=
  L.presheaf.map (homOfLE h).op s

theorem resL_resL (h : W ≤ V) (l : V ≤ U) (s : Γ(L,U)) :
    resL (L := L) h (resL (L := L) l s) = resL (L := L) (h.trans l) s := by
  change (L.presheaf.map (homOfLE l).op ≫ L.presheaf.map (homOfLE h).op) s = _
  rw [← Functor.map_comp]
  rfl

theorem resL_smul (h : V ≤ U) (a : Γ(T,U)) (s : Γ(L,U)) :
    resL (L := L) h (a • s) = restrict h a • resL (L := L) h s :=
  PresheafOfModules.map_smul L.val _ _ _

abbrev Generator (L : T.Modules) (U : T.Opens) :=
  GeneratorSections T.toRingedSpace L U

def narrow (h : V ≤ U) (s : Generator L U) : Generator L V :=
  generatorSectionsRestrict T.toRingedSpace L h s

theorem generator_bijective (s : Generator L U) :
    Function.Bijective (fun c : Γ(T,U) => c • (show Γ(L,U) from s.val)) := by
  have hs : resL (L := L) (le_refl U) s.val = s.val := by
    change (L.presheaf.map (𝟙 (op U))) s.val = _
    erw [L.presheaf.map_id]
    rfl
  change Function.Bijective (fun c : Γ(T,U) => c • (show Γ(L,U) from s.val))
  rw [← hs]
  exact s.property U le_rfl

theorem unit_between (s t : Generator L U) :
    ∃ c : Γ(T,U), IsUnit c ∧ c • (show Γ(L,U) from s.val) = t.val := by
  obtain ⟨c,hc,_⟩ := generators_unique_unit _ _ (generator_bijective s) (generator_bijective t)
  exact ⟨c, c.isUnit, hc⟩

theorem generator_of_stalk [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property L]
    (s : Γ(L,U)) (hs : ∀ (x : T) (hx : x ∈ U), IsStalkBasis L x (L.presheaf.germ U x hx s)) :
    ∃ z : Generator L U, z.val = s := by
  let : Stacks.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr inferInstance
  refine ⟨⟨s, fun V h => ?_⟩, rfl⟩
  apply Stacks.SheafOfModules.bijective_smul_of_forall_germ_notMem_maximalIdeal_smul_top
    (X := T.toRingedSpace) L s V h
  intro y hy
  exact Stacks.SheafOfModules.notMem_maximalIdeal_smul_top_of_bijective_toSpanSingleton
    (R := T.presheaf.stalk y) (M := L.presheaf.stalk y) (σ := L.presheaf.germ U y (h hy) s)
    (hs y (h hy))

set_option maxHeartbeats 600000 in
theorem generators_over_pullback (g : S ⟶ T) [SheafOfModules.IsInvertible T.presheaf
    T.ringCatSheaf.property L] [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property
      ((Scheme.Modules.pullback g).obj L)] (z : T) :
    ∃ U : T.Opens, z ∈ U ∧ ∃ (s : Generator L U)
      (w : Generator ((Scheme.Modules.pullback g).obj L) (g ⁻¹ᵁ U)),
      w.val = pullbackUnitSections g L U s.val := by
  obtain ⟨U,hz,t,ht⟩ := isTrivializedNear_of_isInvertible L z
  obtain ⟨s,hs⟩ := generator_of_stalk (L := L) (U := U) t ht
  refine ⟨U,hz,s,?_⟩
  rw [hs]
  apply generator_of_stalk (L := (Scheme.Modules.pullback g).obj L) (U := g ⁻¹ᵁ U)
    (pullbackUnitSections g L U t)
  intro y hy
  rw [← pullbackStalk_germ g L y U hy t]
  exact IsStalkBasis.pullbackStalk (p := g) (x := y) (L := L) (ht (g y) hy)

end HartshorneC.Ratios
