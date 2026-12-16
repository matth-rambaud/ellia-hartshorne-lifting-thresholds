module
public import HartshorneC.DivisorSheafStalk
public import HartshorneC.OddRamification
public import HartshorneC.PinchOddUnramified
public import StacksFrontier.AlgebraicGeometry.RelativeDifferentialStalkMap.Scheme

/-! A stalkwise criterion in terms of ordinary Kähler differentials. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Hom IsLocalRing
open Stacks.ModuleStalkSpecialization Stacks.RelativeDifferentialStalkMap
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y S : Scheme}

def SimpleRamification (F : X ⟶ Y) : Prop :=
  ∀ x : X, IsClosed ({x} : Set X) →
    letI : Algebra (Y.presheaf.stalk (F x)) (X.presheaf.stalk x) := (F.stalkMap x).hom.toAlgebra
    maximalIdeal (X.presheaf.stalk x) ≤ Module.annihilator (X.presheaf.stalk x)
      Ω[X.presheaf.stalk x⁄Y.presheaf.stalk (F x)]

theorem simpleSupport_of_ramification (F : X ⟶ Y) (g : Y ⟶ S) (h : SimpleRamification F) :
    SimpleSupport (cokernel (projectionDifferential F g)) := by
  classical
  intro x hx
  let M := cokernel (projectionDifferential F g)
  let N := relativeDifferentials F
  let : Algebra (Y.presheaf.stalk (F x)) (X.presheaf.stalk x) := (F.stalkMap x).hom.toAlgebra
  let := stalkModule M x
  let := stalkModule N x
  let e : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
    ((Stacks.PullbackTensorIso.stalkRestrictEquiv (Z := X.toRingedSpace) (z := x) M).symm.trans
      (((BranchSheaf.stalkFunctor X x).mapIso (projectionDifferentialCokernelIso F g)).toLinearEquiv)).trans
      (Stacks.PullbackTensorIso.stalkRestrictEquiv (Z := X.toRingedSpace) (z := x) N)
  let e' : N.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] Ω[X.presheaf.stalk x⁄Y.presheaf.stalk (F x)] :=
    relativeDifferentialsStalkKaehlerEquiv F x
  exact (h x hx).trans (e.trans e').annihilator_eq.ge

#print axioms simpleSupport_of_ramification
end HartshorneC.OddSplit
