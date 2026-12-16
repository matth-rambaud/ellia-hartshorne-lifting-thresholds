module

public import HartshorneC.DivisorVanishingTrunc
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.Cohomology.AffineBase

namespace HartshorneC

universe u

/-- Ordinary global sections, viewed as an abelian group, are corepresented by
the structure sheaf. -/
private def sectionsForgetIsoCoyonedaUnit (X : Scheme.{u}) :
    moduleGlobalSections X ⋙ forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u} ≅
      preadditiveCoyoneda.obj (op X.unitModule) := by
  let e (F : X.Modules) : (X.unitModule ⟶ F) ≃+ Γ(F, ⊤) :=
    { __ := (Scheme.Modules.unitHomEquivTop F).symm
      map_add' := fun _ _ => rfl }
  refine (NatIso.ofComponents (fun F => (e F).toAddCommGrpIso) ?_).symm
  intro F G f
  ext t
  rfl

/-- Ext out of the structure sheaf, viewed as an abelian group, is the underlying
group of the corresponding right-derived global sections module. -/
theorem nonempty_ext_unit_iso_derived_sections
    (X : Scheme.{u}) [HasExt.{u} X.Modules] (F : X.Modules) (j : ℕ) :
    Nonempty ((extFunctorObj X.unitModule j).obj F ≅
      (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).obj
        (((moduleGlobalSections X).rightDerived j).obj F)) := by
  let T := forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}
  let G := moduleGlobalSections X
  let A := G ⋙ T
  let α := sectionsForgetIsoCoyonedaUnit X
  have : A.Additive := Functor.additive_of_iso α.symm
  have : PreservesFiniteLimits A := preservesFiniteLimits_of_natIso α.symm
  obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived A X.unitModule α j
  let β := Stacks.Cohomology.ModuleComparison.rightDerivedCompIso G T A (Iso.refl _) j
  exact ⟨e.app F ≪≫ β.symm.app F⟩

/-- Vanishing of Ext out of the structure sheaf is equivalent to vanishing of the
derived global sections module in the same degree. -/
theorem subsingleton_ext_unit_iff_isZero_derived_sections
    (X : Scheme.{u}) [HasExt.{u} X.Modules] (F : X.Modules) (j : ℕ) :
    Subsingleton (Ext.{u} X.unitModule F j) ↔
      IsZero (((moduleGlobalSections X).rightDerived j).obj F) := by
  obtain ⟨e⟩ := nonempty_ext_unit_iso_derived_sections X F j
  constructor
  · intro h
    exact module_isZero_of_forget₂_isZero _ ((AddCommGrpCat.isZero_iff_subsingleton.mpr h).of_iso e.symm)
  · intro h
    exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Functor.map_isZero _ h).of_iso e)

/-- A closed immersion preserves vanishing of the cohomology expressed as Ext
out of the structure sheaf. -/
theorem subsingleton_ext_unit_pushforward_of_closedImmersion
    {Z X : Scheme.{u}} [HasExt.{u} Z.Modules] [HasExt.{u} X.Modules]
    (i : Z ⟶ X) [IsClosedImmersion i] (G : Z.Modules) (j : ℕ)
    (hv : Subsingleton (Ext.{u} Z.unitModule G j)) :
    Subsingleton (Ext.{u} X.unitModule ((Scheme.Modules.pushforward i).obj G) j) := by
  apply (subsingleton_ext_unit_iff_isZero_derived_sections X _ j).mpr
  have hz := (subsingleton_ext_unit_iff_isZero_derived_sections Z G j).mp hv
  exact (Functor.map_isZero (ModuleCat.restrictScalars i.appTop.hom) hz).of_iso
    (Stacks.Cohomology.ClosedImmersion.cohomologyObjIsoPushforward i G j)

/-- Vanishing of cohomology on the ambient scheme of a closed immersion implies
the corresponding vanishing on the closed subscheme. -/
theorem subsingleton_ext_unit_of_closedImmersion_pushforward
    {Z X : Scheme.{u}} [HasExt.{u} Z.Modules] [HasExt.{u} X.Modules]
    (i : Z ⟶ X) [IsClosedImmersion i] (G : Z.Modules) (j : ℕ)
    (hv : Subsingleton (Ext.{u} X.unitModule ((Scheme.Modules.pushforward i).obj G) j)) :
    Subsingleton (Ext.{u} Z.unitModule G j) := by
  have hx := (subsingleton_ext_unit_iff_isZero_derived_sections X _ j).mp hv
  have hz := hx.of_iso (Stacks.Cohomology.ClosedImmersion.cohomologyObjIsoPushforward i G j).symm
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz
  apply (subsingleton_ext_unit_iff_isZero_derived_sections Z G j).mpr
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

/-- The cohomology of an invertible module on a flat principal truncation vanishes
in every degree where the cohomology of its special-fibre restriction vanishes. -/
theorem subsingleton_ext_unit_of_trunc_fibre
    {R K : Type} [CommRing R] [IsDomain R] [CommRing K] (π : R) (hπ : π ≠ 0)
    (n j : ℕ) (hn : 0 < n)
    (red : Trunc π n →+* K) (hs : Function.Surjective red)
    (hk : RingHom.ker red = Ideal.span {truncMap π n π})
    {X X₀ : Scheme} [HasExt.{0} X.Modules] [HasExt.{0} X₀.Modules]
    {p : X ⟶ Spec (.of (Trunc π n))} [Flat p]
    {p₀ : X₀ ⟶ Spec (.of K)} {i : X₀ ⟶ X}
    (h : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom red))) (F : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property F]
    (hv : Subsingleton (Ext.{0} X₀.unitModule ((Scheme.Modules.pullback i).obj F) j)) :
    Subsingleton (Ext.{0} X.unitModule F j) := by
  have : IsClosedImmersion i := MorphismProperty.IsStableUnderBaseChange.of_isPullback h.flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom red) hs)
  exact subsingleton_ext_of_trunc_fibre_pushforward π hπ n j hn red hs hk h _ F
    (subsingleton_ext_unit_pushforward_of_closedImmersion i _ j hv)

end HartshorneC
