module

public import HartshorneC.FullPrimeCurveDifferentialCoordinates
public import HartshorneC.FullPrimeCurveAffineBasis
public import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle

/-! Differential frames for smooth surfaces. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HartshorneC.Full

/-- On a smooth morphism of relative dimension two, every neighbourhood of
a point contains an affine neighbourhood carrying a differential frame. -/
theorem exists_differentialFrame {X Y : Scheme} (f : X ⟶ Y) [SmoothOfRelativeDimension 2 f]
    (V : X.Opens) {x : X} (hx : x ∈ V) :
    ∃ U : X.Opens, x ∈ U ∧ U ≤ V ∧ IsAffineOpen U ∧ Nonempty (DifferentialFrame f U) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  let F := f.relativeDifferentials
  have hrank : SheafOfModules.IsFiniteLocallyFreeOfRank F 2 :=
    f.isFiniteLocallyFreeOfRank_relativeDifferentials_of_relativeDimension
      (SmoothOfRelativeDimension.relativeDimension 2 f)
  obtain ⟨q, hfree, hfin⟩ := hrank.exists_isFiniteLocallyFreeOfRankData
  have hcov : iSup q.X = ⊤ := (Opens.coversTop_iff _ q.X).mp q.coversTop
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcov ▸ Opens.mem_top x)
  let W : X.Opens := q.X j
  have : IsIso (q.generators j).π := hfree.isIso j
  let eW : F.restrict W.ι ≅ Scheme.Modules.free W.toScheme (Fin 2) :=
    ((Scheme.Modules.overFunctorEquiv W).app F).symm ≪≫
      (Scheme.Modules.overEquiv W).functor.mapIso (asIso (q.generators j).π).symm ≪≫
      Scheme.Modules.overEquivFunctorObjFree W _ ≪≫ SheafOfModules.freeFunctor.mapIso (hfin j).some.toIso
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ W ⊓ V from ⟨hj, hx⟩) (W ⊓ V).isOpen
  have hle : U ≤ W ⊓ V := hUW
  let eU := Scheme.Modules.restrictFreeOfLE (hle.trans inf_le_left) F (Fin 2) eW
  have : F.IsQuasicoherent := f.isQuasicoherent_relativeDifferentials
  let b := affineSectionBasisOfIsoFree F hU eU
  exact ⟨U, hxU, hle.trans inf_le_right, hU,
    ⟨⟨b, affineStalkBasis F hU b, affineStalkBasis_repr_germ F hU b⟩⟩⟩

#print axioms exists_differentialFrame

end HartshorneC.Full
