module

public import HartshorneC.WittCoverRows
public import HartshorneC.WittCoverLocal

/-! Comparing projective morphisms on any standard affine chart containing their images. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjEulerSequence

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (a : Fin 4)
  {f g : Z ⟶ wittProjectiveSpace R}

/-- The base morphism and the coordinate ratios determine a morphism with image in a
standard affine chart. -/
theorem eq_of_wittChartRatio_eq
    (hf : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ wittCoordinateOpen R a)
    (hg : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ wittCoordinateOpen R a)
    (hbase : f ≫ wittProjectiveStructure R = g ≫ wittProjectiveStructure R)
    (hr : ∀ j : Fin 4, f.appLE (wittCoordinateOpen R a) ⊤ hf (chartFracSection R 3 a j) =
      g.appLE (wittCoordinateOpen R a) ⊤ hg (chartFracSection R 3 a j)) : f = g := by
  let V := wittCoordinateOpen R a
  have he : f.appLE V ⊤ hf = g.appLE V ⊤ hg := by
    apply CommRingCat.hom_ext
    apply wittChartRingHom_ext R a
    · intro r
      change f.appLE V ⊤ hf (wittChartEquiv R a (MvPolynomial.C r)) =
        g.appLE V ⊤ hg (wittChartEquiv R a (MvPolynomial.C r))
      rw [wittChartEquiv_C]
      have hh : (wittProjectiveStructure R).appLE ⊤ V le_top ≫ f.appLE V ⊤ hf =
          (wittProjectiveStructure R).appLE ⊤ V le_top ≫ g.appLE V ⊤ hg := by
        rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
          Stacks.TwistPullbackPinned.appLE_congr_hom hbase]
      exact ConcreteCategory.congr_hom hh ((Scheme.ΓSpecIso (.of R)).inv.hom r)
    · exact hr
  have ht : f.resLE V ⊤ hf = g.resLE V ⊤ hg := by
    have : IsAffine V.toScheme := wittCoordinateOpen_isAffine R a
    apply ext_of_isAffine
    rw [← cancel_epi V.topIso.inv,
      Stacks.ProjGlobalSectionsAppTop.topIso_inv_resLE_appTop f hf,
      Stacks.ProjGlobalSectionsAppTop.topIso_inv_resLE_appTop g hg, he]
  have hw := congrArg (· ≫ V.ι) ht
  rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι] at hw
  simpa only [← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp]
    using congrArg (Z.topIso.inv ≫ ·) hw

#print axioms eq_of_wittChartRatio_eq

end HartshorneC.WittCurve
