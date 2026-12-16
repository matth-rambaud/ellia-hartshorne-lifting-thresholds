module

public import HartshorneC.DivisorVanishingIdealTwist
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
public import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic

/-!
# Serre vanishing for the odd-characteristic twists
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule)

namespace HartshorneC

universe u

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

/-- Serre vanishing for the tensor product of a fixed coherent module
and a fixed invertible module twisted by positive multiples of an
ample invertible module. -/
theorem exists_subsingleton_ext_unit_idealTensor_twist
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [HasExt.{u} X.Modules]
    (f : X ⟶ Spec (.of R)) [IsProper f]
    (K A H : X.Modules) [SheafOfModules.IsCoherent K]
    [Stacks.Ample.IsInvertibleModule X A] [Stacks.Ample.IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Subsingleton (Ext.{u} X.unitModule (idealTensor K (twistModule X H A ((p * n : ℕ) : ℤ))) 1) := by
  let F := idealTensor K A
  have : SheafOfModules.IsCoherent F := SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X K A
  obtain ⟨N, hN⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      f F H ((Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH)
  refine ⟨N, fun n hn => ?_⟩
  let d : ℤ := ((p * n : ℕ) : ℤ)
  have hz := hN (p * n) 1 (hn.trans (Nat.le_mul_of_pos_left n hp)) Nat.one_pos
  have hv : Subsingleton (Ext.{u} X.unitModule (twistModule X H F d) 1) :=
    (subsingleton_ext_unit_iff_isZero_derived_sections X _ 1).mpr
      (Stacks.Cohomology.Affine.isZero_rightDerived_evaluation_of_isZero_Hgroup
        X.ringCatSheaf ⊤ 1 _ hz)
  let e : twistModule X H F d ≅ idealTensor K (twistModule X H A d) :=
    Stacks.SheafOfModules.tensorSheafAssociator X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) K A
      (Stacks.Ample.tensorPowModule X H d)
  exact subsingleton_ext_of_iso_target X.unitModule e 1 hv

#print axioms exists_subsingleton_ext_unit_idealTensor_twist

end HartshorneC
