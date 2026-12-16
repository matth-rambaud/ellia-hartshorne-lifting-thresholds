module

public import HartshorneC.DivisorVanishingFibre
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.CoherentSerreVanishing

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ProjectiveCohomology
open Stacks.Cohomology.AffineBase
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every twist on polynomial projective space has vanishing cohomology in
degrees strictly between zero and the relative dimension. -/
theorem subsingleton_ext_unit_projective_twistingSheaf
    (R : Type u) [CommRing R] (n : ℕ)
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading R n)).Modules]
    (d : ℤ) (j : ℕ) (hj : 0 < j) (hjn : j < n) :
    Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading R n)).unitModule
      (twistingSheaf (polyGrading R n) d) j) := by
  have hz := Stacks.ProjectiveSpace.Cohomology.isZero_twistCohomology R n d j (by
    rintro (⟨he, -⟩ | ⟨he, -⟩) <;> omega)
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz
  apply (subsingleton_ext_unit_iff_isZero_derived_sections
    (AlgebraicGeometry.Proj (polyGrading R n)) _ j).mpr
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

/-- Serre vanishing for the twists of a coherent module, stated in the same Ext
language as the divisor obstruction. -/
theorem exists_subsingleton_ext_unit_projective_coherent_twist
    (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading R n)).Modules]
    (F : (AlgebraicGeometry.Proj (polyGrading R n)).Modules) (hF : SheafOfModules.IsCoherent F)
    (j : ℕ) (hj : 0 < j) :
    ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d →
      Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading R n)).unitModule
        (twistSheafOfModules (polyGrading R n) F d) j) := by
  obtain ⟨d₀, hd₀⟩ := Stacks.ProjectiveSpace.SerreVanishing.exists_isZero_Hgroup_twist_of_isCoherent
    R n j hj F hF
  refine ⟨d₀, fun d hd => ?_⟩
  apply (subsingleton_ext_unit_iff_isZero_derived_sections
    (AlgebraicGeometry.Proj (polyGrading R n)) _ j).mpr
  exact Stacks.Cohomology.Affine.isZero_rightDerived_evaluation_of_isZero_Hgroup
    (AlgebraicGeometry.Proj (polyGrading R n)).ringCatSheaf ⊤ j _ (hd₀ d hd)

end HartshorneC
