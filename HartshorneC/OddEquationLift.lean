module

public import HartshorneC.DivisorOddConormalDifferential
public import HartshorneC.OddDifferentialLift
public import HartshorneC.OddProjectedObstruction

/-! The projection criterion in terms of an equation differential on the surface. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry.Scheme.Hom Stacks.ConormalSequenceRight Stacks.Divisors

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {C X Y S : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i]
  (j : C ⟶ Y) [IsClosedImmersion j] (f : X ⟶ Y) (comm : i ≫ f = j) (p : Y ⟶ S)

/-- Compare the adjoint of a map on the ideal with the canonical
conormal differential by testing it on sections over affine opens. -/
theorem pullback_eq_conormal_of_equation (q : X ⟶ S)
    (α : Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom ⟶ relativeDifferentials q)
    (hα : ∀ (V : X.Opens)
      (y : (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).val.obj (op V)),
      let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (relativeDifferentials q)
      η.val.app (op V) (α.val.app (op V) y) = η.val.app (op V)
        ((universalRelativeDerivation q).d (Stacks.Conormal.idealSection i V y))) :
    (Scheme.Modules.pullback i).map α = closedConormalDifferential i q := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h := adj.unit.naturality α
  rw [Functor.id_map, Functor.comp_map] at h
  rw [← h]
  apply sub_eq_zero.mp
  apply Scheme.IdealSheafData.hom_eq_zero_of_app_affineOpens
  intro U y
  exact sub_eq_zero.mpr ((hα U.val y).trans
    (conormalDifferential_canonicalConormalQuotientMap i q U.val y).symm)

/-- Differential of a morphism to a smooth ambient space. -/
abbrev projectionDifferential :
    (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p) :=
  relativeDifferentialsMap f p (f ≫ p) (𝟙 S) (by simp)

theorem split_of_surface_differential [HasExt.{u} X.Modules]
    (hC : Smooth (i ≫ (f ≫ p)))
    (α : Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom ⟶ relativeDifferentials (f ≫ p))
    (hα : (Scheme.Modules.pullback i).map α = closedConormalDifferential i (f ≫ p))
    (hz : α ≫ cokernel.π (projectionDifferential f p) = 0)
    (hv : Subsingleton (Ext.{u} (C := X.Modules) (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)
      (kernel (projectionDifferential f p)) 1)) :
    ∃ σ : closedConormal i ⟶ closedConormal j,
      σ ≫ specialConormalComparison i j f comm = 𝟙 _ := by
  obtain ⟨b, hb⟩ := lift_restricted_differential i (projectionDifferential f p) α hz hv
  let e := (Scheme.Modules.pullbackCongr comm.symm).app (relativeDifferentials p) ≪≫
    (Scheme.Modules.pullbackComp i f).symm.app (relativeDifferentials p)
  apply exists_section_specialConormalComparison_of_differential i j f comm p hC (b ≫ e.inv)
  change (b ≫ e.inv) ≫ e.hom ≫ (Scheme.Modules.pullback i).map (projectionDifferential f p) = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, hb, hα]

#print axioms pullback_eq_conormal_of_equation
#print axioms split_of_surface_differential

end HartshorneC.OddSplit
