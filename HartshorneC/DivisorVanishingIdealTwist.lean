module

public import HartshorneC.DivisorVanishingIdeal
public import StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.TwistPowers
public import StacksFrontier.AlgebraicGeometry.ProjectionFormula.Basic
public import StacksFrontier.AlgebraicGeometry.TwistFlatness.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules twistingSheaf)
open Stacks.AlgebraicGeometry.ProjTwistFunctor (twistFunctor)

namespace HartshorneC

universe u v

/-- Tensor product of two scheme modules in the spelling used by projective twists
and the closed-immersion projection formula. -/
abbrev idealTensor {X : Scheme.{u}} (F G : X.Modules) : X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj F).obj G

/-- The projection formula for a closed immersion, in the scheme module category. -/
def immersionTensorIso {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Z.Modules) (L : X.Modules) :
    idealTensor ((Scheme.Modules.pushforward i).obj F) L ≅
      (Scheme.Modules.pushforward i).obj (idealTensor F ((Scheme.Modules.pullback i).obj L)) :=
  Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso i F L

section Proj

variable {A : Type u} [CommRing A] {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y S : Scheme.{u}} (j : Y ⟶ S) (i : S ⟶ AlgebraicGeometry.Proj 𝒜)

/-- The twist of a twisting sheaf is the twisting sheaf of the sum of the degrees. -/
def twistOfTwistingSheafIso (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤)
    (a b : ℤ) :
    (show (AlgebraicGeometry.Proj 𝒜).Modules from twistSheafOfModules 𝒜 (twistingSheaf 𝒜 a) b) ≅
      twistingSheaf 𝒜 (a + b) :=
  @asIso _ _ _ _ (Stacks.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap 𝒜 a b)
    (Stacks.AlgebraicGeometry.ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin 𝒜 hgen a b)

/-- Twist the nested ideal sequence in projective space. -/
def immersionIdealTwistSequence (e : ℤ) : ShortComplex (AlgebraicGeometry.Proj 𝒜).Modules :=
  let T : (AlgebraicGeometry.Proj 𝒜).Modules ⥤ (AlgebraicGeometry.Proj 𝒜).Modules := twistFunctor 𝒜 e
  letI : T.PreservesZeroMorphisms :=
    Stacks.AlgebraicGeometry.ProjTwistFunctor.preservesZeroMorphisms_twistFunctor 𝒜 e
  (immersionIdealSequence j i).map T

theorem immersionIdealTwistSequence_shortExact
    (hgen : Algebra.adjoin (𝒜 0) (Set.range fun a : 𝒜 1 => (a : A)) = ⊤)
    [IsClosedImmersion i] (e : ℤ) : (immersionIdealTwistSequence 𝒜 j i e).ShortExact :=
  Stacks.AlgebraicGeometry.TwistFlatness.shortExact_map_twistFunctor_of_adjoin_degree_one 𝒜
    hgen e (immersionIdealSequence_shortExact j i)

def immersionIdealTwistSequence_middleIso (e : ℤ) :
    (immersionIdealTwistSequence 𝒜 j i e).X₂ ≅ twistSheafOfModules 𝒜 (immersionIdeal (j ≫ i)) e :=
  (twistFunctor 𝒜 e).mapIso (immersionIdealSequence_middleIso j i)

def immersionIdealTwistSequence_rightIso [IsClosedImmersion i] (e : ℤ) :
    (immersionIdealTwistSequence 𝒜 j i e).X₃ ≅ (Scheme.Modules.pushforward i).obj
      (idealTensor (immersionIdeal j) ((Scheme.Modules.pullback i).obj (twistingSheaf 𝒜 e))) :=
  (twistFunctor 𝒜 e).mapIso (immersionIdealSequence_rightIso j i) ≪≫
    immersionTensorIso i (immersionIdeal j) (twistingSheaf 𝒜 e)

/-- The two ambient vanishings for the nested ideal sequence give the first
cohomology vanishing of the relative ideal after restriction of the twist. -/
theorem subsingleton_ext_unit_of_twisted_ideal_sequence
    (hgen : Algebra.adjoin (𝒜 0) (Set.range fun a : 𝒜 1 => (a : A)) = ⊤)
    [IsClosedImmersion i] [HasExt.{u} S.Modules] [HasExt.{u} (AlgebraicGeometry.Proj 𝒜).Modules]
    (e : ℤ)
    (hleft : Subsingleton (Ext.{u} (AlgebraicGeometry.Proj 𝒜).unitModule
      (twistSheafOfModules 𝒜 (immersionIdeal i) e) 2))
    (hmiddle : Subsingleton (Ext.{u} (AlgebraicGeometry.Proj 𝒜).unitModule
      (twistSheafOfModules 𝒜 (immersionIdeal (j ≫ i)) e) 1)) :
    Subsingleton (Ext.{u} S.unitModule
      (idealTensor (immersionIdeal j) ((Scheme.Modules.pullback i).obj (twistingSheaf 𝒜 e))) 1) := by
  let L := (AlgebraicGeometry.Proj 𝒜).unitModule
  let E := immersionIdealTwistSequence 𝒜 j i e
  have hl : Subsingleton (Ext.{u} L E.X₁ 2) := hleft
  have hm : Subsingleton (Ext.{u} L E.X₂ 1) :=
    subsingleton_ext_of_iso_target L (immersionIdealTwistSequence_middleIso 𝒜 j i e).symm 1 hmiddle
  have he : E.ShortExact := immersionIdealTwistSequence_shortExact 𝒜 j i hgen e
  have hr : Subsingleton (Ext.{u} L E.X₃ 1) :=
    subsingleton_ext_right_of_shortExact L he 1 hm hl
  apply subsingleton_ext_unit_of_closedImmersion_pushforward i _ 1
  exact subsingleton_ext_of_iso_target L (immersionIdealTwistSequence_rightIso 𝒜 j i e) 1 hr

end Proj

end HartshorneC
