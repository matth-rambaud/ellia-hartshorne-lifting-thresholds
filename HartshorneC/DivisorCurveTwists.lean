module

public import HartshorneC.DivisorVanishingForms
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.ProjectiveSpace.SerreVanishing (adjoin_one_polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules twistingSheaf
  algebraicGeometry_isInvertible_twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {r : ℕ} {S : Scheme.{u}}

/-- The ambient twist restricted to a closed subscheme of projective space. -/
abbrev curveTwist (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k r)) (a : ℤ) : S.Modules :=
  (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k r) a)

/-- The twists multiply by adding the degrees. -/
def curveTwistTensorIso (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k r)) (a b : ℤ) :
    idealTensor (curveTwist i a) (curveTwist i b) ≅ curveTwist i (a + b) := by
  let 𝒜 := polyGrading k r
  let P := AlgebraicGeometry.Proj 𝒜
  let F : P.Modules := twistingSheaf 𝒜 a
  let G : P.Modules := twistingSheaf 𝒜 b
  let T := Scheme.Modules.pullback i
  let e : T.obj (idealTensor F G) ≅ idealTensor (T.obj F) (T.obj G) :=
    @asIso _ _ _ _ (Stacks.RingedSpace.comparison i.toLRSHom.toShHom F G)
      (Stacks.RingedSpace.comparison_isIso i.toLRSHom.toShHom F G)
  exact e.symm ≪≫ T.mapIso (twistOfTwistingSheafIso 𝒜 (adjoin_one_polyGrading k r) a b)

/-- The degree-zero twist on the closed subscheme is its structure sheaf. -/
def curveTwistZeroIso (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k r)) :
    curveTwist i 0 ≅ S.unitModule :=
  (Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k r)) ≪≫
    Scheme.Modules.pullbackUnitIso i

theorem curveTwist_isInvertible (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k r)) (a : ℤ) :
    SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property (curveTwist i a) := by
  let 𝒜 := polyGrading k r
  let P := AlgebraicGeometry.Proj 𝒜
  let L : P.Modules := twistingSheaf 𝒜 a
  let : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
    algebraicGeometry_isInvertible_twistingSheaf 𝒜 (adjoin_one_polyGrading k r) a
  exact Stacks.InvertiblePullback.isInvertible_pullback' i.toLRSHom.toShHom L

/-- Serre vanishing for the restriction of the projective twists, by pushing the
fixed coherent module to projective space. -/
theorem exists_subsingleton_ext_unit_curveTwist
    [HasExt.{u} S.Modules] [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules]
    (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k r)) [IsClosedImmersion i]
    (G : S.Modules) (hG : G.IsCoherent) (j : ℕ) (hj : 0 < j) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e → Subsingleton (Ext.{u} S.unitModule (idealTensor G (curveTwist i e)) j) := by
  let P := AlgebraicGeometry.Proj (polyGrading k r)
  let F := (Scheme.Modules.pushforward i).obj G
  have : IsNoetherian P := Stacks.AlgebraicGeometry.Proj.isNoetherian_proj (polyGrading k r)
  let : G.IsCoherent := hG
  have hF : F.IsCoherent := isCoherent_pushforward_of_isClosedImmersion i G
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_projective_coherent_twist k r F hF j hj
  refine ⟨b, fun e he => subsingleton_ext_unit_of_closedImmersion_pushforward i _ j ?_⟩
  exact subsingleton_ext_of_iso_target P.unitModule
    (immersionTensorIso i G (twistingSheaf (polyGrading k r) e)) j (hb e he)

end HartshorneC
