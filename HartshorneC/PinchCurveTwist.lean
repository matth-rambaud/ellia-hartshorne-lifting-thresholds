module

public import HartshorneC.PinchSurfaceCartierTwist
public import StacksFrontier.AlgebraicGeometry.ProjTwistDegreeOneCover.Basic
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.ZeroTwist
public import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Strict

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.Divisors Stacks.Ample Stacks.ProjectiveChart

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The restriction of the degree `m` ambient twist to an embedded scheme. -/
abbrev embeddedTwist {k : Type} [CommRing k] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of k)) (m : ℤ) : X.Modules :=
  (Scheme.Modules.pullback i).obj (twistingSheaf (grading k) m)

instance projectiveTwist_isInvertible (k : Type) [CommRing k] (m : ℤ) :
    IsInvertibleModule (polynomialP3 (.of k)) (twistingSheaf (grading k) m) :=
  algebraicGeometry_isInvertible_twistingSheaf (grading k) (adjoin_degree_one k) m

instance embeddedTwist_isInvertible {k : Type} [CommRing k] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of k)) (m : ℤ) : IsInvertibleModule X (embeddedTwist i m) :=
  Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback i _

/-- The positive tensor power of the restricted hyperplane bundle is the
restriction of the corresponding ambient twist. -/
def embeddedTwist_tensorPowIso {k : Type} [CommRing k] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of k)) (n : ℕ) :
    tensorPowModule X (embeddedTwist i 1) (n : ℤ) ≅ embeddedTwist i n :=
  (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso i (twistingSheaf (grading k) 1) n).symm ≪≫
    (Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf (grading k)
        (adjoin_degree_one k) n)

/-- The coordinate variables give a degree-one cover of polynomial
projective three-space. -/
theorem polynomialP3_degreeOneCover (k : Type) [CommRing k] :
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover (grading k) := by
  apply top_unique
  rw [← Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 3]
  exact iSup_le fun j => le_iSup_of_le (⟨MvPolynomial.X j, X_mem_degree_one k j⟩ : grading k 1) le_rfl

/-- The restriction of the product of two twists is their sum twist. -/
def embeddedTwist_addIso {k : Type} [CommRing k] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of k)) (n m : ℤ) :
    Stacks.RelativeVeryAmple.tensorModules X (embeddedTwist i n) (embeddedTwist i m) ≅
      embeddedTwist i (n + m) :=
  (Stacks.RelativeVeryAmple.pullbackTensorModulesIso i _ _).symm ≪≫
    (Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (grading k)
        (polynomialP3_degreeOneCover k) n m)

/-- The degree zero restricted twist is the structure sheaf. -/
def embeddedTwist_zeroIso {k : Type} [CommRing k] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of k)) : embeddedTwist i 0 ≅ unitModule X :=
  (Scheme.Modules.pullback i).mapIso
    (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (grading k)) ≪≫
      Stacks.RelativeAmple.pullbackUnitModuleIso i

/-- Twisting an associated Cartier sheaf back by the negative hyperplane
degree recovers the original line bundle. -/
def twistedCartierIso_of_positive_twist {k : Type} [CommRing k] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of k)) (C : X.IdealSheafData) (N : X.Modules) (m : ℤ)
    (e : invertibleSheaf' C ≅ Stacks.RelativeVeryAmple.tensorModules X N (embeddedTwist i m)) :
    twistedCartierSheaf i C (-m) ≅ N := by
  let T := embeddedTwist i
  let eT : Stacks.RelativeVeryAmple.tensorModules X (T m) (T (-m)) ≅ unitModule X :=
    embeddedTwist_addIso i m (-m) ≪≫ eqToIso (congrArg T (add_neg_cancel m)) ≪≫ embeddedTwist_zeroIso i
  exact Stacks.RelativeVeryAmple.tensorModulesMapIso X e (Iso.refl _) ≪≫
    Stacks.TensorSheafSpellingIso.tensorModulesAssociator X N (T m) (T (-m)) ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl N) eT ≪≫
    Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor X N

#print axioms twistedCartierIso_of_positive_twist

end HartshorneC
