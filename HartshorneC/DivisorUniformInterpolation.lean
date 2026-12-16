module

public import HartshorneC.DivisorUniformInterpolationKernel
public import HartshorneC.DivisorUniformTwistedKernel

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.AffineProjectionFormula
open Stacks.SheafOfModules.Invertible (tensorModuleFunctor)
open Stacks.ProjectiveCohomology (polyGrading projModelMap)
open Stacks.ProjectiveSpace.SerreVanishing (adjoin_one_polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules twistingSheaf
  algebraicGeometry_isInvertible_twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A single degree bound gives restriction onto the twisted ambient ideal
along a fixed closed subscheme, including after any extension of the field. -/
theorem exists_surjective_pullbackGlobalSections_idealSheaf_twist_fieldExtension
    (k : Type u) [Field k] (r : ℕ)
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules]
    (I J : (AlgebraicGeometry.Proj (polyGrading k r)).IdealSheafData) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e →
      ∀ (K : Type u) [Field K] (η : k →+* K)
        [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading K r)).Modules],
        let a := projModelMap r η
        Function.Surjective (pullbackGlobalSections (J.comap a).subschemeι
          (twistSheafOfModules (polyGrading K r) (immersionIdeal (I.comap a).subschemeι) e)) := by
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_idealSheaf_and_product_twist_fieldExtension k r I J
  refine ⟨b, ?_⟩
  intro e he K hK η hExt
  let a := projModelMap r η
  let P := AlgebraicGeometry.Proj (polyGrading K r)
  let I' := I.comap a
  let J' := J.comap a
  let F : P.Modules := immersionIdeal I'.subschemeι
  let L : P.Modules := twistingSheaf (polyGrading K r) e
  let : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.property L :=
    algebraicGeometry_isInvertible_twistingSheaf (polyGrading K r) (adjoin_one_polyGrading K r) e
  let T := tensorModuleFunctor L
  let j := J'.subschemeι
  let iso := restrictionKernel_tensorIso j F L ≪≫ T.mapIso (restrictionKernelIdealIsoProduct I' J')
  exact surjective_pullbackGlobalSections_of_ext_one_kernel j (idealTensor F L)
    (subsingleton_ext_of_iso_target P.unitModule iso.symm 1 (hb e he K η).2)

end HartshorneC
