module

public import HartshorneC.DivisorVanishingIdeal
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIdealSequence
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open Stacks.Divisors
open Stacks.ProjectiveCohomology (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace HartshorneC

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ideal of the zero scheme of a regular section is identified with a
chosen tensor inverse of the section's invertible module. -/
def immersionIdealIsoOfRegularSection {X : Scheme.{u}} (L M : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (s : L.sections) (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s)
    (θ : M ⊗ L ≅ X.unitModule) :
    immersionIdeal (AlgebraicGeometry.zeroScheme X L (s.eval (op ⊤))).subschemeι ≅ M := by
  let i := (AlgebraicGeometry.zeroScheme X L (s.eval (op ⊤))).subschemeι
  let f : M ⟶ X.unitModule := ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≫ θ.hom
  let q := Scheme.Modules.unitToPushforwardUnit i
  have hseq : ∃ hz : f ≫ q = 0, (ShortComplex.mk f q hz).ShortExact :=
    shortExact_zeroScheme_ideal_of_tensorIsoUnit X L s hs M θ
  have hex := hseq.choose_spec
  exact (kernelIsKernel q).conePointUniqueUpToIso hex.fIsKernel

/-- The projective zero scheme defined by a homogeneous polynomial. -/
def formZeroScheme (k : Type u) [Field k] (n d : ℕ) (q : polyGrading k n d) :
    (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData :=
  letI := algebraicGeometry_isInvertible_twistingSheaf (polyGrading k n)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) k) (d : ℤ)
  AlgebraicGeometry.zeroScheme (AlgebraicGeometry.Proj (polyGrading k n)) (twistingSheafModule (polyGrading k n) (d : ℤ))
    (degreeSection (polyGrading k n) d q)

/-- A nonzero homogeneous polynomial of degree `d` cuts out a hypersurface of
ideal sheaf `𝒪(-d)`. -/
def immersionIdealIsoOfForm (k : Type u) [Field k] (n d : ℕ) (q : polyGrading k n d)
    (hq : (q : MvPolynomial (Fin (n + 1)) k) ≠ 0) :
    immersionIdeal (formZeroScheme k n d q).subschemeι ≅
      twistingSheaf (polyGrading k n) (-(d : ℤ)) := by
  let 𝒜 := polyGrading k n
  let P := AlgebraicGeometry.Proj 𝒜
  let L : P.Modules := twistingSheafModule 𝒜 (d : ℤ)
  let M : P.Modules := twistingSheafModule 𝒜 (-(d : ℤ))
  have hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set (MvPolynomial (Fin (n + 1)) k)) = ⊤ :=
    MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) k
  letI : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
    algebraicGeometry_isInvertible_twistingSheaf 𝒜 hgen (d : ℤ)
  letI : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M :=
    algebraicGeometry_isInvertible_twistingSheaf 𝒜 hgen (-(d : ℤ))
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k n
  let s : L.sections := Stacks.PresheafOfModules.sectionOfTop L.val (degreeSection 𝒜 d q)
  have hs : s.eval (op ⊤) = degreeSection 𝒜 d q :=
    Stacks.PresheafOfModules.sectionOfTop_val_top L.val (degreeSection 𝒜 d q)
  have hreg := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s
    (hs.trans_ne (Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k n d q hq))
  have θ : M ⊗ L ≅ P.unitModule := twistNegTensorIsoUnit 𝒜 hgen (d : ℤ)
  have he := immersionIdealIsoOfRegularSection L M s hreg θ
  let J (x : Γ(L, ⊤)) : P.Modules := immersionIdeal (AlgebraicGeometry.zeroScheme P L x).subschemeι
  change immersionIdeal (AlgebraicGeometry.zeroScheme P L (degreeSection 𝒜 d q)).subschemeι ≅ M
  exact eqToIso (congrArg J hs).symm ≪≫ he

end HartshorneC
