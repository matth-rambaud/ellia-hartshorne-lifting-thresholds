module
public import HartshorneC.OddPencilFinite
public import HartshorneC.IncidenceOddProjectionDerivative
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs

/-! Local coordinate charts on a smooth surface. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace IsLocalRing
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}

private theorem lft_smooth_aux (g : X ⟶ Y) [Smooth g] : LocallyOfFiniteType g := inferInstance

theorem etale_pair (p : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 p]
    (g : X ⟶ Y) [SmoothOfRelativeDimension 2 (g ≫ p)]
    (x : X) (hx : IsClosed ({x} : Set X))
    (hspan : maximalIdeal (X.presheaf.stalk x) ≤
      Ideal.map (g.stalkMap x).hom (maximalIdeal (Y.presheaf.stalk (g x)))) :
    EtaleAt g x := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 2 _
  have : Smooth (g ≫ p) := SmoothOfRelativeDimension.smooth 2 _
  have : LocallyOfFiniteType (g ≫ p) := lft_smooth_aux _
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g p
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace p
  have hy : IsClosed ({g x} : Set Y) := g.closedPoints_subset_preimage_closedPoints hx
  have : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth_over_field (g ≫ p) x
  have : IsRegularLocalRing (Y.presheaf.stalk (g x)) := isRegularLocalRing_stalk_of_smooth_over_field p (g x)
  have he : Ideal.map (g.stalkMap x).hom (maximalIdeal (Y.presheaf.stalk (g x))) =
      maximalIdeal (X.presheaf.stalk x) :=
    le_antisymm (by rw [Ideal.map_le_iff_le_comap, maximalIdeal_comap]) hspan
  have : IsIso (g.residueFieldMap x) := isIso_residueFieldMap_of_isClosed g p x hx
  let : Algebra (Y.residueField (g x)) (X.residueField x) := (g.residueFieldMap x).hom.toAlgebra
  have hb : Function.Bijective (g.residueFieldMap x).hom := ConcreteCategory.bijective_of_isIso _
  have hfin : Module.Finite (Y.residueField (g x)) (X.residueField x) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) hb.surjective
  have hsep : Algebra.IsSeparable (Y.residueField (g x)) (X.residueField x) :=
    Algebra.IsSeparable.of_bijective_algebraMap hb
  have hun : UnramifiedAt g x := ((unramifiedAt_tfae g x).out 7 1).1 (And.intro he (And.intro hfin hsep))
  apply etaleAt_of_unramifiedAt_of_ringKrullDim_eq g x hun
  have h₁ := smooth_local_dimension 2 (g ≫ p) x
  have h₂ := smooth_local_dimension 2 p (g x)
  rw [topologicalKrullDimAt_eq_krullDimOfRing_stalk k X (g ≫ p) x hx] at h₁
  rw [topologicalKrullDimAt_eq_krullDimOfRing_stalk k Y p (g x) hy] at h₂
  exact h₁.trans h₂.symm
#print axioms etale_pair
end HartshorneC.OddSplit
