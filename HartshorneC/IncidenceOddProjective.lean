module

public import HartshorneC.OddGraphWitt
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.ProjectiveSchemes
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.Components

/-!
# Projectivity and ample sheaves on Legendre products

The Weierstrass embedding restricts the ample hyperplane sheaf to each
Legendre model. Projectivity of the product then gives an ample
invertible sheaf whose restriction to the Witt special fibre is ample.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open AlgebraicGeometry.ModuliEllipticCurves
open HartshorneC.OddGraph

namespace HartshorneC.IncidenceLegendre

universe u

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every Legendre plane cubic is projective over its coefficient ring. -/
theorem isProjective_family {R : Type u} [CommRing R] (param : R) :
    IsProjective (family param).map := by
  let S := Spec (CommRingCat.of R)
  have hS : HasAmpleInvertibleSheaf S := Scheme.Modules.exists_isAmple_of_isAffine S
  refine (isProjective_iff_isProper_and_hasAmpleInvertibleSheaf (family param).map hS).mpr
    ⟨inferInstanceAs (IsProper (Weierstrass.projectionOf (curve param))), ?_⟩
  let A := MvPolynomial.homogeneousSubmodule (Fin 3) R
  let L : (AlgebraicGeometry.Proj A).Modules := twistingSheaf A 1
  let i := Weierstrass.embeddingOf (curve param)
  have : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj A) L :=
    Stacks.ProjectiveSpace.isInvertibleModule_twistingSheaf_homogeneousSubmodule R 2 1
  refine (hasAmpleInvertibleSheaf_iff (family param).total).mpr
    ⟨(Scheme.Modules.pullback i).obj L, inferInstance, ?_⟩
  exact Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion i L
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one R 2)

/-- The product of two Legendre models is projective over the common
coefficient ring. -/
theorem isProjective_productProjection {R : Type u} [CommRing R] (param param' : R) :
    IsProjective (productProjection param param') :=
  ((isProjective_family param').pullback_fst (family param).map).comp (isProjective_family param)

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- The projective Witt product carries an ample invertible sheaf whose
pullback to the product of the special fibres is ample and invertible. -/
theorem exists_ample_productSpecialization (θ θ' : W₂) {param' : k}
    (hθ' : red θ' = param') :
    ∃ (H : (product θ θ').Modules)
      (hH : Stacks.Ample.IsInvertibleModule (product θ θ') H)
      (hH₀ : Stacks.Ample.IsInvertibleModule (product (red θ) param')
        ((Scheme.Modules.pullback (productSpecialization p k θ θ' hθ')).obj H)),
      @Scheme.Modules.IsAmple (product θ θ') H hH ∧
        @Scheme.Modules.IsAmple (product (red θ) param')
          ((Scheme.Modules.pullback (productSpecialization p k θ θ' hθ')).obj H) hH₀ := by
  let r := productSpecialization p k θ θ' hθ'
  have : IsClosedImmersion r := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_productSpecialization p k θ θ' hθ').flip
    (isClosedImmersion_wittReductionSpec p k)
  have hS : HasAmpleInvertibleSheaf (Spec (CommRingCat.of W₂)) :=
    Scheme.Modules.exists_isAmple_of_isAffine _
  obtain ⟨H, hH, hamp⟩ :=
    ((isProjective_iff_isProper_and_hasAmpleInvertibleSheaf
      (productProjection θ θ') hS).mp (isProjective_productProjection θ θ')).2
  exact ⟨H, hH, inferInstance, hamp,
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion r H hamp⟩

#print axioms isProjective_family
#print axioms isProjective_productProjection
#print axioms exists_ample_productSpecialization

end HartshorneC.IncidenceLegendre
