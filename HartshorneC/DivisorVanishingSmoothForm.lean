module

public import HartshorneC.DivisorVanishingCanonical
public import HartshorneC.DivisorVanishingSurfaceDuality
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SmoothDualizingModule
public import HartshorneC.SmoothDimension
public import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Duality

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- In every sufficiently large degree, a smooth projective hypersurface containing
a fixed subscheme that is an effective Cartier divisor in the hypersurface has
vanishing first cohomology for the divisor's positive twist. -/
theorem exists_subsingleton_ext_unit_invertibleSheaf_of_smooth_form
    (k : Type u) [Field k] {Y : Scheme.{u}} [Nonempty Y]
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k 3)).Modules]
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion f] :
    ∃ d₀ : ℕ, ∀ (d : ℕ) (_ : d₀ ≤ d) (q : polyGrading k 3 d)
      (_ : (q : MvPolynomial (Fin 4) k) ≠ 0),
      let S := (formZeroScheme k 3 d q).subscheme
      let i := (formZeroScheme k 3 d q).subschemeι
      let p := i ≫ projToSpecCoeff k 3
      ∀ [HasExt.{u} S.Modules] [SmoothOfRelativeDimension 2 p]
        (j : Y ⟶ S) [IsClosedImmersion j] (_ : j ≫ i = f) [Stacks.Divisors.IsEffectiveCartierDivisor j.ker],
        Subsingleton (Ext.{u} S.unitModule (Stacks.Divisors.invertibleSheaf j.ker) 1) := by
  obtain ⟨d₀, hd₀⟩ := exists_subsingleton_ext_unit_invertibleSheaf_form_of_dualizingIso k f
  refine ⟨d₀, ?_⟩
  intro d hd q hq S i p hS hsmooth j hj hji hD
  let e := (d : ℤ) - 4
  let W := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) e)
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (formZeroScheme k 3 d q).subschemeι)
  have : IsProper (projToSpecCoeff k 3) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  have : IsProper p := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 3))
  have : Smooth p := SmoothOfRelativeDimension.smooth 2 p
  have : Nonempty S := Nonempty.map j inferInstance
  have hCM := smooth_over_field_CM p
  have hequi := smooth_equidimensional 2 p
  have hdim := smooth_dimension 2 p
  have hprincipal := immersionIdealIsoOfForm k 3 d q hq
  have ecan := hypersurfaceCanonicalIso k 1 i (d : ℤ) hprincipal
  have he : (d : ℤ) - ((1 + 2 : ℕ) : ℤ) - 1 = e := by dsimp [e]; omega
  have eW : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) 2 ≅ W :=
    ecan ≪≫ (Scheme.Modules.pullback i).mapIso (eqToIso (congrArg (twistingSheaf (polyGrading k 3)) he))
  obtain ⟨eω⟩ := (nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth p 2).2
  exact hd₀ d hd q hq hCM hequi hdim j hji (eω ≪≫ eW)

end HartshorneC
