module
public import HartshorneC.OddPairSplit
public import HartshorneC.DivisorOddBertiniHorizontal
public import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-! Local criterion for reduced finite scheme-theoretic ramification support. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ModuleStalkSpecialization
open Stacks.AlgebraicGeometry.CoherenceCriteria Stacks.AlgebraicGeometry.CoherentTFAE
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X : Scheme} [IsLocallyNoetherian X]

theorem stalk_annihilator (M : X.Modules) [M.IsCoherent] (x : X) :
    letI := stalkModule M x
    IdealSheafData.stalk (annihilatorIdeal M) x =
      Module.annihilator (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx, ideal_annihilatorIdeal]
  have : Module.Finite Γ(X,U) Γ(M,U) := moduleFinite_sections M ⟨U,hU⟩
  have : M.IsQuasicoherent := (isQuasicoherent_isFiniteType_of_isCoherent M).1
  let := stalkModule M x
  let := sectionsStalkModule M hx
  let : Algebra Γ(X,U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x,hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x,hx⟩
  have := isScalarTower_sectionsStalk M hx
  have := isLocalizedModule_germₗ M hU hx
  let S := (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  have : Module.Flat Γ(X,U) (X.presheaf.stalk x) := IsLocalization.flat _ S
  change Ideal.map (algebraMap Γ(X,U) (X.presheaf.stalk x)) (Module.annihilator Γ(X,U) Γ(M,U)) = _
  rw [ann_extension_eq_ann_baseChange_module]
  exact (IsLocalizedModule.isBaseChange S (X.presheaf.stalk x) (germₗ M hx)).equiv.annihilator_eq

theorem reduced_finite_of_field_stalks (Y : Scheme) [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → IsField (Y.presheaf.stalk y)) :
    IsReduced Y ∧ (Set.univ : Set Y).Finite ∧ ∀ y : Y, IsClosed ({y} : Set Y) := by
  have hc (y : Y) : IsClosed ({y} : Set Y) := by
    obtain ⟨z,hz,hy⟩ := exists_specializes_closedPoint Y y
    have e := ringKrullDim_eq_zero_of_isField (h z hz)
    rw [ringKrullDim_stalk_eq_coheight] at e
    have hm : IsMax z := Order.coheight_eq_zero.mp (by simpa using e)
    have hzy := Scheme.le_iff_specializes.mpr hy
    have he : z = y := Inseparable.eq ((Scheme.le_iff_specializes.mp (hm hzy)).antisymm hy)
    exact he ▸ (mem_closedPoints_iff.mp hz)
  have : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := fun y => by
    have : IsDomain (Y.presheaf.stalk y) := (h y (hc y)).isDomain
    exact isReduced_of_noZeroDivisors
  refine ⟨isReduced_of_isReduced_stalk Y, ?_, hc⟩
  rw [← sUnion_irreducibleComponents (X := Y)]
  refine NoetherianSpace.finite_irreducibleComponents.sUnion fun C hC => ?_
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  rw [← hη, (hc η).closure_eq]
  exact Set.finite_singleton η

def SimpleSupport (M : X.Modules) : Prop :=
  ∀ x : X, IsClosed ({x} : Set X) →
    letI := stalkModule M x
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≤
      Module.annihilator (X.presheaf.stalk x) (M.presheaf.stalk x)

theorem simpleSupport_reduced [CompactSpace X]
    (M : X.Modules) [M.IsCoherent] (h : SimpleSupport M) :
    let I := annihilatorIdeal M
    IsReduced I.subscheme ∧ (I.support : Set X).Finite ∧
      ∀ z ∈ I.support, IsClosed ({z} : Set X) := by
  let I := annihilatorIdeal M
  have : IsNoetherian X := ⟨⟩
  have hc (y : I.subscheme) (hy : IsClosed ({y} : Set I.subscheme)) :
      IsClosed ({I.subschemeι y} : Set X) := by
    simpa only [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap {y} hy
  have hf (y : I.subscheme) (hy : IsClosed ({y} : Set I.subscheme)) :
      IsField (I.subscheme.presheaf.stalk y) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq,
      ← IsLocalRing.map_maximalIdeal_of_surjective (I.subschemeι.stalkMap y).hom
        (I.subschemeι.stalkMap_surjective y), Ideal.map_eq_bot_iff_le_ker,
      IdealSheafData.ker_stalkMap_subschemeι, stalk_annihilator]
    exact h _ (hc y hy)
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : NoetherianSpace I.subscheme := I.subschemeι.isClosedEmbedding.isEmbedding.noetherianSpace
  obtain ⟨hr, hfin, hall⟩ := reduced_finite_of_field_stalks I.subscheme hf
  refine ⟨hr,?_,?_⟩
  · rw [← I.range_subschemeι, ← Set.image_univ]
    exact hfin.image _
  · intro z hz
    obtain ⟨y,rfl⟩ := (show z ∈ Set.range I.subschemeι by rwa [I.range_subschemeι])
    exact hc y (hall y)

#print axioms simpleSupport_reduced
end HartshorneC.OddSplit
