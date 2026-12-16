module

public import HartshorneC.DivisorCurveIdealRestriction
public import HartshorneC.DivisorVanishingForms

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.ProjectiveSpace.SerreVanishing (adjoin_one_polyGrading adjoin_range_one_polyGrading)
open Stacks.AlgebraicGeometry.ProjTwistFunctor (twistFunctor)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules twistingSheaf
  algebraicGeometry_isInvertible_twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In the ideal sequence of a subscheme of a hypersurface, vanishing on the
twisted relative ideal implies vanishing on the twisted ambient ideal. -/
theorem subsingleton_ext_unit_projectiveIdeal_of_relativeIdeal
    (k : Type u) [Field k] (n : ℕ) (hn : 1 < n) {C S : Scheme.{u}}
    [HasExt.{u} S.Modules] [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k n)).Modules]
    (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
    (j : C ⟶ S) (b e : ℤ)
    (principal : immersionIdeal i ≅ twistingSheaf (polyGrading k n) b)
    (hv : Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal j)
      ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) e))) 1)) :
    Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading k n)).unitModule
      (twistSheafOfModules (polyGrading k n) (immersionIdeal (j ≫ i)) e) 1) := by
  let 𝒜 := polyGrading k n
  let P := AlgebraicGeometry.Proj 𝒜
  let L : P.Modules := P.unitModule
  let T : P.Modules ⥤ P.Modules := twistFunctor 𝒜 e
  let E := immersionIdealTwistSequence 𝒜 j i e
  have hlIso : E.X₁ ≅ twistingSheaf 𝒜 (b + e) :=
    T.mapIso principal ≪≫ twistOfTwistingSheafIso 𝒜 (adjoin_one_polyGrading k n) b e
  have hl : Subsingleton (Ext.{u} L E.X₁ 1) := subsingleton_ext_of_iso_target L hlIso.symm 1
    (subsingleton_ext_unit_projective_twistingSheaf k n (b + e) 1 (by decide) hn)
  have hr : Subsingleton (Ext.{u} L E.X₃ 1) := subsingleton_ext_of_iso_target L
    (immersionIdealTwistSequence_rightIso 𝒜 j i e).symm 1
    (subsingleton_ext_unit_pushforward_of_closedImmersion i _ 1 hv)
  have he : E.ShortExact := immersionIdealTwistSequence_shortExact 𝒜 j i
    (adjoin_range_one_polyGrading k n) e
  exact subsingleton_ext_of_iso_target L (immersionIdealTwistSequence_middleIso 𝒜 j i e) 1
    (subsingleton_ext_middle_of_shortExact L he 1 hl hr)

/-- Vanishing on the twisted relative ideal of a curve in a hypersurface gives
surjectivity of restriction from the ambient polynomial projective space. -/
theorem surjective_pullbackGlobalSections_of_relativeIdeal
    (k : Type u) [Field k] (n : ℕ) (hn : 1 < n) {C S : Scheme.{u}}
    [HasExt.{u} S.Modules] [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k n)).Modules]
    (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
    (j : C ⟶ S) [IsClosedImmersion j] (b e : ℤ)
    (principal : immersionIdeal i ≅ twistingSheaf (polyGrading k n) b)
    (hv : Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal j)
      ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) e))) 1)) :
    Function.Surjective (pullbackGlobalSections (j ≫ i) (twistingSheaf (polyGrading k n) e)) := by
  let 𝒜 := polyGrading k n
  let P := AlgebraicGeometry.Proj 𝒜
  let F : P.Modules := twistingSheaf 𝒜 e
  have : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.property F :=
    algebraicGeometry_isInvertible_twistingSheaf 𝒜 (adjoin_one_polyGrading k n) e
  exact surjective_pullbackGlobalSections_of_ext_one_idealTensor (j ≫ i) F
    (subsingleton_ext_unit_projectiveIdeal_of_relativeIdeal k n hn i j b e principal hv)

end HartshorneC
