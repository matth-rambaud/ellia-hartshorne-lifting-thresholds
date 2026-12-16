module

public import HartshorneC.DivisorVanishingCanonicalCancellation
public import StacksFrontier.AlgebraicGeometry.Conormal.AdjunctionFormula
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.CanonicalSheaf

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Adjunction for a smooth hypersurface in projective space: its top relative
differentials are the restriction of the degree of the equation minus the
dimension of ambient projective space minus one. -/
def hypersurfaceCanonicalIso
    (k : Type u) [Field k] (m : ℕ) {S : Scheme.{u}}
    (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k (m + 2))) [IsClosedImmersion i]
    [SmoothOfRelativeDimension (m + 1) (i ≫ projToSpecCoeff k (m + 2))]
    (d : ℤ) (eI : immersionIdeal i ≅ twistingSheaf (polyGrading k (m + 2)) (-d)) :
    Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials
      (i ≫ projToSpecCoeff k (m + 2))) ((m + 1 : ℕ) : ℤ) ≅
      (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k (m + 2))
        (d - ((m + 2 : ℕ) : ℤ) - 1)) := by
  let n := m + 2
  let p := projToSpecCoeff k n
  let T := Scheme.Modules.pullback i
  have : SmoothOfRelativeDimension n p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k n
  apply hypersurfaceCanonicalIsoOfConormalTensor k n i _ d eI
  refine T.mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k n).symm ≪≫ ?_
  have h := Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i p m
  let c : (Stacks.ConormalSequenceRight.conormalShortComplex i p).X₁ ≅
      (Stacks.Conormal.conormalSheaf i : S.Modules) :=
    Stacks.ConormalSequenceUnramifiedPair.conormalSheafComparisonIso i
  exact h ≪≫ whiskerRightIso (C := S.Modules) c _

end HartshorneC
