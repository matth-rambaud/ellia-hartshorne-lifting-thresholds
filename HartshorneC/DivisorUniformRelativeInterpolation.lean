module

public import HartshorneC.DivisorUniformInterpolation
public import HartshorneC.DivisorUniformInterpolationAffine

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ProjectiveCohomology (polyGrading projModelMap)
open Stacks.ProjectiveSpace.SerreVanishing (adjoin_one_polyGrading adjoin_range_one_polyGrading)
open Stacks.AlgebraicGeometry.AffineBaseChange (isQuasicoherent_pullback)
open Stacks.AlgebraicGeometry.ProjTwistFunctor (twistFunctor)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules twistingSheaf
  algebraicGeometry_isInvertible_twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For fixed ambient ideals, a single bound makes the twisted relative
ideal of `Y` in each containing `S` restrict onto its sections over the
affine subscheme cut out by `J`. The bound survives arbitrary field extension. -/
theorem exists_surjective_pullbackGlobalSections_relativeIdeal_twist_fieldExtension
    (k : Type u) [Field k] (r : ℕ)
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules]
    (I J : (AlgebraicGeometry.Proj (polyGrading k r)).IdealSheafData) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e →
      ∀ (K : Type u) [Field K] (η : k →+* K)
        [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading K r)).Modules],
      let a := projModelMap r η
      let Z := (J.comap a).subscheme
      ∀ [IsAffine Z] {Y S : Scheme.{u}} [IsLocallyNoetherian S]
        (i : S ⟶ AlgebraicGeometry.Proj (polyGrading K r)) [IsClosedImmersion i]
        (y : Y ⟶ S) [IsClosedImmersion y] (_ : (y ≫ i).ker = I.comap a)
        (j : Z ⟶ S) (_ : j ≫ i = (J.comap a).subschemeι),
        Function.Surjective (pullbackGlobalSections j (idealTensor (immersionIdeal y)
          ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K r) e)))) := by
  obtain ⟨b, hb⟩ := exists_surjective_pullbackGlobalSections_idealSheaf_twist_fieldExtension k r I J
  refine ⟨b, ?_⟩
  intro e he K hK η hExt a Z hZ Y S hS i hi y hy hyk j hj
  let P := AlgebraicGeometry.Proj (polyGrading K r)
  let : IsNoetherian P := Stacks.AlgebraicGeometry.Proj.isNoetherian_proj (polyGrading K r)
  let L : P.Modules := twistingSheaf (polyGrading K r) e
  let Li := (Scheme.Modules.pullback i).obj L
  let G := idealTensor (immersionIdeal y) Li
  let F₀ := immersionIdeal (I.comap a).subschemeι
  let F : P.Modules := idealTensor F₀ L
  let : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.property L :=
    algebraicGeometry_isInvertible_twistingSheaf (polyGrading K r) (adjoin_one_polyGrading K r) e
  have hL : L.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible L
  have hF₀ : F₀.IsCoherent := immersionIdeal_isCoherent (I.comap a).subschemeι
  have hY₀ : (immersionIdeal y).IsCoherent := immersionIdeal_isCoherent y
  let : F.IsQuasicoherent := @AlgebraicGeometry.tensorSheaf_isQuasicoherent P.toRingedSpace F₀ L
    (@isQuasicoherent_of_isCoherent _ _ P.ringCatSheaf F₀ hF₀) hL
  let : G.IsQuasicoherent := @AlgebraicGeometry.tensorSheaf_isQuasicoherent S.toRingedSpace (immersionIdeal y) Li
    (@isQuasicoherent_of_isCoherent _ _ S.ringCatSheaf _ hY₀) (@isQuasicoherent_pullback S P i L hL)
  let E := immersionIdealTwistSequence (polyGrading K r) y i e
  let T := twistFunctor (polyGrading K r) e
  have hE : E.ShortExact := immersionIdealTwistSequence_shortExact (polyGrading K r) y i
    (adjoin_range_one_polyGrading K r) e
  let : Epi E.g := hE.epi_g
  let iso₀ : immersionIdeal (y ≫ i) ≅ F₀ := immersionIdealIsoOfKernelEq _ _
    (hyk.trans (Scheme.IdealSheafData.ker_subschemeι _).symm)
  let left : E.X₂ ≅ F := immersionIdealTwistSequence_middleIso (polyGrading K r) y i e ≪≫ T.mapIso iso₀
  let right := immersionIdealTwistSequence_rightIso (polyGrading K r) y i e
  let q : F ⟶ (Scheme.Modules.pushforward i).obj G := left.inv ≫ E.g ≫ right.hom
  let : Epi q := inferInstanceAs (Epi (left.inv ≫ E.g ≫ right.hom))
  let q' := ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv F G).symm q
  let : Epi q' := epi_closedImmersion_adjoint_hom i q
  have hres : Function.Surjective (pullbackGlobalSections (j ≫ i) F) := by
    change Function.Surjective (pullbackGlobalSections (j ≫ i) (idealTensor F₀ L))
    rw [hj]
    exact hb e he K η
  exact surjective_restriction_of_epi_pullback_of_isAffine i j F G q' hres

end HartshorneC
