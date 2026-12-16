module

public import HartshorneC.PinchCurveBertini
public import HartshorneC.PinchCurveDimension

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors Stacks.Ample Stacks.RelativeVeryAmple

namespace HartshorneC

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
attribute [local instance] Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

/-- Every sufficiently high twist of an invertible module by an ample
invertible module on a smooth proper integral surface over an algebraically
closed field is represented by a smooth geometrically integral curve. -/
theorem eventually_exists_smooth_curve_of_ample_twist
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme}
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [IsIntegral X]
    (hdim : topologicalKrullDim X = (2 : WithBot ℕ∞))
    (N H : X.Modules) [IsInvertibleModule X N] [IsInvertibleModule X H]
    (hH : IsAmple X H) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ C : X.IdealSheafData, Nonempty C.subscheme ∧ IsEffectiveCartierDivisor C ∧
        SmoothOfRelativeDimension 1 (C.subschemeι ≫ p) ∧ GeometricallyIntegral (C.subschemeι ≫ p) ∧
        Nonempty (invertibleSheaf' C ≅
          Stacks.RelativeVeryAmple.tensorModules X N (tensorPowModule X H (n : ℤ))) := by
  obtain ⟨n₀, hn₀, hfamily⟩ :=
    Stacks.VeryAmpleFixedTwist.eventually_familyImmersion_tensor p N H hH inferInstance
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  let M : X.Modules := MonoidalCategoryStruct.tensorObj N (tensorPowModule X H (n : ℤ))
  obtain ⟨C, hC, hsm, hirr, ⟨e⟩⟩ := exists_smooth_irreducible_cartier_of_familyImmersion
    p M (hfamily n hn) hdim.ge
  obtain ⟨hrel, hint⟩ := smoothGeomIntegral_curve_of_cartier p hdim C hC
  exact ⟨C, inferInstance, hC, hrel, hint,
    ⟨e ≪≫ Stacks.AmplePullbackPart1.tensorIsoTensorModules X N (tensorPowModule X H (n : ℤ))⟩⟩

#print axioms eventually_exists_smooth_curve_of_ample_twist

end HartshorneC
