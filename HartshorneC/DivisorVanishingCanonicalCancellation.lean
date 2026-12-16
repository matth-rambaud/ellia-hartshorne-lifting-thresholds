module

public import HartshorneC.DivisorVanishingForms
public import StacksFrontier.AlgebraicGeometry.CartierConormal.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.ProjectiveCohomology (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] MvPolynomial.gradedAlgebra

/-- In the determinant of the conormal sequence of a hypersurface, cancel the
conormal line bundle through its inverse twist. -/
def hypersurfaceCanonicalIsoOfConormalTensor
    (k : Type u) [Field k] (n : ℕ) {S : Scheme.{u}}
    (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
    (B : S.Modules) (d : ℤ)
    (eI : immersionIdeal i ≅ twistingSheaf (polyGrading k n) (-d))
    (eH : (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) (-((n : ℤ) + 1))) ≅
      idealTensor (Stacks.Conormal.conormalSheaf i) B) :
    B ≅ (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) (d - (n : ℤ) - 1)) := by
  let 𝒜 := polyGrading k n
  let P := AlgebraicGeometry.Proj 𝒜
  let T := Scheme.Modules.pullback i
  let tensorPullback (E F : P.Modules) : T.obj (E ⊗ F) ≅ T.obj E ⊗ T.obj F :=
    @asIso _ _ _ _ (Stacks.RingedSpace.comparison i.toLRSHom.toShHom E F)
      (Stacks.RingedSpace.comparison_isIso i.toLRSHom.toShHom E F)
  let L : P.Modules := twistingSheaf 𝒜 d
  let Linv : P.Modules := twistingSheaf 𝒜 (-d)
  let A := T.obj Linv
  let A' := T.obj L
  let H := T.obj (twistingSheaf 𝒜 (-((n : ℤ) + 1)))
  let C : S.Modules := Stacks.Conormal.conormalSheaf i
  let c : C ≅ A :=
    (Stacks.CartierConormal.conormalSheafIsoPullbackSelf i) ≪≫ T.mapIso eI
  let h : H ≅ A ⊗ B := eH ≪≫ whiskerRightIso c B
  have hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set (MvPolynomial (Fin (n + 1)) k)) = ⊤ :=
    MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) k
  let t₀ : L ⊗ Linv ≅ P.unitModule :=
    twistOfTwistingSheafIso 𝒜 hgen d (-d) ≪≫ eqToIso (congrArg (twistingSheaf 𝒜) (add_neg_cancel d)) ≪≫
      Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit 𝒜
  let t : A' ⊗ A ≅ 𝟙_ S.Modules :=
    (tensorPullback L Linv).symm ≪≫ T.mapIso t₀ ≪≫ Scheme.Modules.pullbackUnitIso i
  let mult : A' ⊗ H ≅ T.obj (twistingSheaf 𝒜 (d + (-((n : ℤ) + 1)))) :=
    (tensorPullback L (twistingSheaf 𝒜 (-((n : ℤ) + 1)))).symm ≪≫
      T.mapIso (twistOfTwistingSheafIso 𝒜 hgen d (-((n : ℤ) + 1)))
  let eB : B ≅ T.obj (twistingSheaf 𝒜 (d + (-((n : ℤ) + 1)))) :=
    (λ_ B).symm ≪≫ whiskerRightIso t.symm B ≪≫ α_ A' A B ≪≫ whiskerLeftIso A' h.symm ≪≫ mult
  exact eB ≪≫ T.mapIso (eqToIso (congrArg (twistingSheaf 𝒜) (by omega)))

end HartshorneC
