module

public import HartshorneC.OddEquationLift
public import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.Support
public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteType
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Triangle
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Differentials
public import StacksFrontier.AlgebraicGeometry.Perfect.SupportPullback.Basic

/-! A curve avoiding the support of the differential cokernel has formally unramified projection. -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory CategoryTheory.Limits

namespace HartshorneC.OddSplit

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C X Y S : Scheme.{u}} (i : C ⟶ X) [IsImmersion i]
  (f : X ⟶ Y) (q : Y ⟶ S)

/-- By the transitivity sequence, the relative differentials of the projection
are the cokernel of its differential over the base. -/
def projectionDifferentialCokernelIso :
    cokernel (projectionDifferential f q) ≅ relativeDifferentials f := by
  have hexact := (toRelativeDifferentials_exact f q).choose_spec
  letI := toRelativeDifferentials_epi f q
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) hexact.gIsCokernel

/-- If an immersion avoids the support of the cokernel of the differential of
the projection, its composite with that projection is formally unramified.
Finite type of the surface over the base makes the differential cokernel a
finite type module. The exactness argument applies to every immersion. -/
theorem formallyUnramified_comp_of_avoids_projectionDifferential_support
    [LocallyOfFiniteType (f ≫ q)]
    (havoid : ∀ x : C, i x ∉ SheafOfModules.supp (cokernel (projectionDifferential f q))) :
    FormallyUnramified (i ≫ f) := by
  let M := cokernel (projectionDifferential f q)
  let hfinite : M.IsFiniteType :=
    Scheme.Modules.isFiniteType_cokernel (projectionDifferential f q) inferInstance
  have hM : IsZero ((Scheme.Modules.pullback i).obj M) := by
    refine Stacks.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty _ ?_
    rw [@SheafOfModules.supp_pullback _ _ i M hfinite]
    exact Set.eq_empty_iff_forall_notMem.2 havoid
  have hz : IsZero ((Scheme.Modules.pullback i).obj (relativeDifferentials f)) :=
    hM.of_iso ((Scheme.Modules.pullback i).mapIso (projectionDifferentialCokernelIso f q)).symm
  let t := relativeDifferentialsMap i f (i ≫ f) (𝟙 Y) (by simp)
  have ht : Epi t := Stacks.ConormalSequenceRight.differentialsMapOver_epi i f
  apply formallyUnramified_of_isZero_relativeDifferentials
  rw [IsZero.iff_id_eq_zero, ← cancel_epi t, Category.comp_id, comp_zero]
  exact hz.eq_of_src _ _

#print axioms formallyUnramified_comp_of_avoids_projectionDifferential_support

end HartshorneC.OddSplit
