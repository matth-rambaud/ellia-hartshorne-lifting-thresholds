module

public import HartshorneC.PinchOddUnramified
public import HartshorneC.DivisorOddEmbedding
public import HartshorneC.OddWittJetsProjection
public import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

/-! Avoidance of ramification and double points implies embeddedness. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HartshorneC.OddSplit

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem separated_structureMap (R : CommRingCat) : IsSeparated (structureMap R) := by
  rw [← projectiveModelIso_hom_structure,
    ← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  let := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R 3
  infer_instance

theorem closed_projection_of_avoidance {k : Type} [Field k] [IsAlgClosed k]
    {C X : Scheme} (i : C ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ P3 (.of k)) (q : X ⟶ Spec (.of k)) [IsProper q]
    (hf : f ≫ structureMap (.of k) = q)
    (havoid : ∀ x : C, i x ∉ SheafOfModules.supp
      (cokernel (projectionDifferential f (structureMap (.of k)))))
    (hinj : Set.InjOn (i ≫ f) (closedPoints C)) :
    IsClosedImmersion (i ≫ f) := by
  have : LocallyOfFiniteType q := inferInstance
  have : IsProper (i ≫ q) := inferInstance
  subst q
  have := separated_structureMap (.of k)
  have := formallyUnramified_comp_of_avoids_projectionDifferential_support i f
    (structureMap (.of k)) havoid
  exact isClosedImmersion_of_injOn_closedPoints (i ≫ f) (i ≫ f ≫ structureMap (.of k))
    (structureMap (.of k)) (Category.assoc _ _ _) hinj

#print axioms closed_projection_of_avoidance

end HartshorneC.OddSplit
