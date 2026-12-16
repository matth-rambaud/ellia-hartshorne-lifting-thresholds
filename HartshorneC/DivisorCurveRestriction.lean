module

public import HartshorneC.DivisorVanishingFiltration
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

namespace HartshorneC

universe u

/-- A short exact sequence with vanishing first cohomology on the kernel is
surjective on global sections. -/
theorem surjective_appTop_of_ext_one_left
    {X : Scheme.{u}} [HasExt.{u} X.Modules] {E : ShortComplex X.Modules} (hE : E.ShortExact)
    (hv : Subsingleton (Ext.{u} X.unitModule E.X₁ 1)) :
    Function.Surjective (E.g.app ⊤) := by
  intro t
  obtain ⟨z, hz⟩ := surjective_comp_of_ext_one_left X.unitModule hE hv
    (Scheme.Modules.unitHomEquivTop E.X₃ t)
  let a : Γ(E.X₂, ⊤) := z.app ⊤ (1 : Γ(X, ⊤))
  refine ⟨a, ?_⟩
  have he := congrArg (fun φ : X.unitModule ⟶ E.X₃ => φ.app ⊤ (1 : Γ(X, ⊤))) hz
  change E.g.app ⊤ a = (Scheme.Modules.unitHomEquivTop E.X₃ t).app ⊤ (1 : Γ(X, ⊤)) at he
  have ht := congrArg (fun s : E.X₃.sections => s.val (op ⊤))
    (Scheme.Modules.unitHomEquiv_unitHomEquivTop E.X₃ t)
  refine he.trans (ht.trans ?_)
  rw [Scheme.Modules.sectionsTopEquiv_val]
  have htop : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) = 𝟙 _ := Subsingleton.elim _ _
  rw [htop, op_id, E.X₃.presheaf.map_id]
  rfl

/-- The kernel of restriction to a closed subscheme is the obstruction to
lifting sections in degree one. -/
theorem surjective_pullbackGlobalSections_of_ext_one_kernel
    {Z X : Scheme.{u}} [HasExt.{u} X.Modules] (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules)
    (hv : Subsingleton (Ext.{u} X.unitModule
      (kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F)) 1)) :
    Function.Surjective (pullbackGlobalSections i F) := by
  let q := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F
  have : Epi q := Stacks.ClosedImmersion.epi_unit_app i F
  let E := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hE : E.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel q) (inferInstanceAs (Mono (kernel.ι q))) ‹Epi q›
  have h := surjective_appTop_of_ext_one_left hE hv
  intro t
  obtain ⟨s, hs⟩ := h t
  exact ⟨s, (congrArg (fun φ => φ s) (pullbackGlobalSections_eq_unit i F)).trans hs⟩

end HartshorneC
