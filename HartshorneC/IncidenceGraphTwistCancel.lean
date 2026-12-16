module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
public import StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.TensorPowerTensor

/-! Liftability across a morphism is invariant under twisting by a liftable invertible module. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample Stacks.RelativeVeryAmple
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence

namespace HartshorneC.IncidenceGraphTwist

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Convert the local rank-one condition to the spelling used by tensor powers. -/
theorem isInvertibleModule_of_isInvertible {X : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    IsInvertibleModule X L :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).2 ‹_›

/-- Twisting an invertible module by any integer power of an invertible module gives
an invertible module. -/
theorem isInvertible_twistModule {X : Scheme.{u}} (K A : X.Modules)
    [IsInvertibleModule X K] [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property A]
    (n : ℤ) : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (twistModule X K A n) := by
  have : IsInvertibleModule X A := isInvertibleModule_of_isInvertible A
  have h : IsInvertibleModule X (twistModule X K A n) :=
    Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules X A (tensorPowModule X K n)
  exact h.toAlgebraicGeometry

/-- If a twist of a module lifts and the twisting line bundle lifts, untwist the chosen lift
to obtain an invertible lift of the original module. -/
theorem exists_invertibleLift_of_twist {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    (A : X₀.Modules) (K : X.Modules) [IsInvertibleModule X K]
    (K₀ : X₀.Modules) [IsInvertibleModule X₀ K₀]
    (eK : (Scheme.Modules.pullback r).obj K ≅ K₀) (n : ℤ)
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (eL : (Scheme.Modules.pullback r).obj L ≅ twistModule X₀ K₀ A n) :
    ∃ M : X.Modules, SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M ∧
      Nonempty ((Scheme.Modules.pullback r).obj M ≅ A) := by
  let M := twistModule X K L (-n)
  refine ⟨M, isInvertible_twistModule K L (-n), ⟨?_⟩⟩
  let ePow : (Scheme.Modules.pullback r).obj (tensorPowModule X K (-n)) ≅
      tensorPowModule X₀ K₀ (-n) :=
    pullbackTensorPowModuleIntIso r K (-n) ≪≫
      tensorPowModuleIsoOfIsoInt X₀ ((Scheme.Modules.pullback r).obj K) K₀ eK (-n)
  exact pullbackTensorModulesIso r L (tensorPowModule X K (-n)) ≪≫
    tensorModulesMapIso X₀ eL ePow ≪≫ twistTwistIso X₀ K₀ A n (-n) ≪≫
    twistModuleCongr X₀ K₀ A (add_neg_cancel n) ≪≫
    tensorModulesMapIso X₀ (Iso.refl A) (tensorPowModuleZeroIso X₀ K₀) ≪≫
    Stacks.SheafOfModules.tensorLeftFunctorObjUnitIso X₀.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X₀) A

#print axioms exists_invertibleLift_of_twist

end HartshorneC.IncidenceGraphTwist
