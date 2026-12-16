module

public import StacksFrontier.AlgebraicGeometry.AffineGlobalGeneration.Basic
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
public import HartshorneC.DivisorUniformHomRestriction

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HartshorneC

universe u

/-- An invertible module on a finite affine spectrum has a global frame. -/
theorem nonempty_iso_unit_of_finite_spec {A : CommRingCat.{u}} [Finite (Spec A)]
    (W : (Spec A).Modules)
    [SheafOfModules.IsInvertible (Spec A).presheaf (Spec A).ringCatSheaf.property W] :
    Nonempty ((Spec A).unitModule ≅ W) := by
  let X := Spec A
  let : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr ‹_›
  obtain ⟨s, hs, -⟩ := Scheme.Modules.exists_sections_finite_subset_nonvanishingOpen_of_spec W
    (E := Set.univ) Set.finite_univ ⊤ (fun _ _ => trivial)
  let t : X.unitModule ⟶ W := W.unitHomEquiv.symm s
  have ht : IsIso t := Stacks.SheafOfModules.isIso_of_isIso_val_app t fun U => by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (fun c : Γ(X, U.unop) => c • s.eval U)
    exact Stacks.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen W s U.unop
      (fun p _ => hs (Set.mem_univ p))
  exact ⟨asIso t⟩

/-- An invertible module on any finite affine scheme has a global frame. -/
theorem nonempty_iso_unit_of_finite_affine {X : Scheme.{u}} [IsAffine X] [Finite X]
    (W : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property W] :
    Nonempty (X.unitModule ≅ W) := by
  let a := X.isoSpec
  let T := Spec Γ(X, ⊤)
  let W' := (Scheme.Modules.pullback a.inv).obj W
  have hl : Function.LeftInverse a.hom a.inv := fun z =>
    congrArg (fun (g : T ⟶ T) => g z) a.inv_hom_id
  have hfin : Finite T := Finite.of_injective a.inv hl.injective
  have hW : SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property W' :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback a.inv W
  obtain ⟨e⟩ := @nonempty_iso_unit_of_finite_spec Γ(X, ⊤) hfin W' hW
  exact ⟨(Scheme.Modules.pullbackUnitIso a.hom).symm ≪≫ (Scheme.Modules.pullback a.hom).mapIso e ≪≫
    (Scheme.Modules.pullbackComp a.hom a.inv).app W ≪≫
    (Scheme.Modules.pullbackCongr a.hom_inv_id).app W ≪≫ (Scheme.Modules.pullbackId X).app W⟩

end HartshorneC
