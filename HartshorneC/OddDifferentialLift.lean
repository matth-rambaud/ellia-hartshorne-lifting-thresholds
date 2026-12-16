module

public import HartshorneC.DivisorVanishingFiltration
public import HartshorneC.OddSplitConormal

/-! Lifting the equation differential before restricting to the curve.
Working with maps from the ideal line avoids choosing a tensor trivialization. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace HartshorneC.OddSplit

universe u v w

theorem lift_of_cokernel_zero_of_ext_one {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] {I A B : C} (d : A ⟶ B) (α : I ⟶ B)
    (hz : α ≫ cokernel.π d = 0) (hv : Subsingleton (Ext.{w} I (kernel d) 1)) :
    ∃ b : I ⟶ A, b ≫ d = α := by
  let q := Abelian.factorThruImage d
  let m := Abelian.image.ι d
  have he : q ≫ m = d := Abelian.image.fac d
  let e : kernel d ≅ kernel q := (kernelIsoOfEq he).symm ≪≫ kernelCompMono q m
  let E := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hE : E.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel q)
      (inferInstanceAs (Mono (kernel.ι q))) (inferInstanceAs (Epi q))
  let a := kernel.lift (cokernel.π d) α hz
  obtain ⟨b, hb⟩ := surjective_comp_of_ext_one_left I hE
    (subsingleton_ext_of_iso_target I e 1 hv) a
  change b ≫ q = a at hb
  refine ⟨b, ?_⟩
  rw [← he, ← Category.assoc, hb]
  exact kernel.lift_ι _ _ _

set_option backward.isDefEq.respectTransparency false

/-- If the equation differential on the curve extends to a map on the
surface which vanishes in the cokernel of df, it lifts under the
degree-one vanishing for the kernel of df. -/
theorem lift_restricted_differential {X C : Scheme.{u}} [HasExt.{u} X.Modules]
    (i : C ⟶ X) [IsClosedImmersion i] {A B : X.Modules} (d : A ⟶ B)
    (α : Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom ⟶ B)
    (hz : α ≫ cokernel.π d = 0)
    (hv : Subsingleton (Ext.{u} (C := X.Modules) (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)
      (kernel d) 1)) :
    ∃ b : closedConormal i ⟶ (Scheme.Modules.pullback i).obj A,
      b ≫ (Scheme.Modules.pullback i).map d = (Scheme.Modules.pullback i).map α := by
  obtain ⟨b, hb⟩ := lift_of_cokernel_zero_of_ext_one (C := X.Modules) d α hz hv
  exact ⟨(Scheme.Modules.pullback i).map b, by rw [← Functor.map_comp, hb]⟩

#print axioms lift_restricted_differential

end HartshorneC.OddSplit
