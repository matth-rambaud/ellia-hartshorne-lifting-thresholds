module

public import HartshorneC.FullPrimeCurveJets
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniJacobianDivisorGlobal

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open Stacks.Divisors Stacks.ImmersionEvaluationSurjective

namespace HartshorneC.PrimeCurveTwist

variable {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) {L : X.Modules}

theorem relativeJet_eq_zero_of_mem_maximalIdeal_sq (x : X)
    {a : X.presheaf.stalk x} (ha : a ∈ maximalIdeal (X.presheaf.stalk x) ^ 2) :
    Full.relativeJet f x a = 0 := by
  let A := X.presheaf.stalk x
  let B := (Spec (.of k)).presheaf.stalk (f x)
  let _ : Algebra B A := (f.stalkMap x).hom.toAlgebra
  let _ : IsLocalHom (algebraMap B A) :=
    show IsLocalHom (f.stalkMap x).hom from inferInstance
  exact PrimeCurveLocalJet.jet_eq_zero_of_mem_maximalIdeal_sq B A ha

set_option maxHeartbeats 600000 in
/-- A section with a nonvanishing relative first jet at every point defines
a smooth zero scheme. -/
theorem smooth_zeroScheme_of_jet_ne_zero [PerfectField k] [Smooth f]
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (m : ∀ x : X, L.presheaf.stalk x)
    (hm : ∀ x, IsStalkBasis L x (m x))
    (hs : ∀ x, Full.relativeJet f x ((hm x).coord ((L.presheaf.Γgerm x).hom s)) ≠ 0) :
    Smooth ((AlgebraicGeometry.zeroScheme X L s).subschemeι ≫ f) := by
  let C := AlgebraicGeometry.zeroScheme X L s
  have : LocallyOfFiniteType (C.subschemeι ≫ f) := inferInstance
  refine AlgebraicGeometry.smooth_zeroScheme_of_forall_notMem_maximalSqSmul L s
    (C.subschemeι ≫ f) (isRegularLocalRing_stalk_of_smooth_over_field f) (fun x _ hx => ?_)
  apply hs x
  apply relativeJet_eq_zero_of_mem_maximalIdeal_sq f x
  have ht := (Stacks.NonvanishingPullback.mem_ideal_smul_top_iff_of_linearEquiv
    (maximalIdeal (X.presheaf.stalk x) ^ 2) (hm x).coord _).mp hx
  rwa [Ideal.smul_eq_mul, Ideal.mul_top] at ht

theorem section_ne_zero_of_jet_ne_zero [Nonempty X] (s : Γ(L, ⊤))
    (m : ∀ x : X, L.presheaf.stalk x) (hm : ∀ x, IsStalkBasis L x (m x))
    (hs : ∀ x, Full.relativeJet f x ((hm x).coord ((L.presheaf.Γgerm x).hom s)) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hs x (by rw [map_zero, map_zero, map_zero])

end HartshorneC.PrimeCurveTwist
