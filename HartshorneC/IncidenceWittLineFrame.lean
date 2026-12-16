module

public import HartshorneC.DivisorWittCechCarry
public import HartshorneC.DivisorWittDividedCech
public import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackGenerator

/-! Local frames of a lifted line bundle and their compatible specializations. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.SheafOfModules

namespace HartshorneC.WittCurve

universe u

variable {X Y : Scheme.{u}} {i : X ⟶ Y} {L : X.Modules} {M : Y.Modules}

/-- The morphism on sections induced by a chosen identification of the
pullback of a lifted line bundle with the special-fibre line bundle. -/
def lineFrameReduction (e : (Scheme.Modules.pullback i).obj M ≅ L) :
    M ⟶ (Scheme.Modules.pushforward i).obj L :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv M L e.hom

/-- A frame of the lifted bundle specializes to a frame through the
specified pullback isomorphism. -/
def lineFrameSpecialization
    (e : (Scheme.Modules.pullback i).obj M ≅ L)
    (hM : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property M)
    {U : Y.Opens} (s : GeneratorSections Y.toRingedSpace M U) :
    GeneratorSections X.toRingedSpace L (i ⁻¹ᵁ U) :=
  generatorMapIso e (i ⁻¹ᵁ U) (pullbackGenerator i M hM U s)

@[simp] theorem lineFrameSpecialization_val
    (e : (Scheme.Modules.pullback i).obj M ≅ L)
    (hM : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property M)
    {U : Y.Opens} (s : GeneratorSections Y.toRingedSpace M U) :
    (lineFrameSpecialization e hM s).val = fiberSection (lineFrameReduction e) U s.val := by
  change _ = (lineFrameReduction e).app U s.val
  rw [lineFrameReduction, Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app]
  rfl

/-- Around a point of the lift, there is a section whose restrictions give
a frame upstairs and whose reductions give a frame downstairs. -/
theorem exists_line_frame_and_fiber_frame
    (e : (Scheme.Modules.pullback i).obj M ≅ L)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property M]
    (y : Y) :
    ∃ (U : Y.Opens), y ∈ U ∧ ∃ (s : Γ(M, U)), ∀ (W : Y.Opens) (h : W ≤ U),
      Function.Bijective (fun a : Γ(Y, W) => a • restrictSection h s) ∧
      Function.Bijective (fun a : Γ(X, i ⁻¹ᵁ W) =>
        a • fiberSection (lineFrameReduction e) W (restrictSection h s)) := by
  let : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr ‹_›
  let : ∀ y : Y.toRingedSpace.carrier,
      IsLocalRing (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk Y.toRingedSpace y) :=
    fun y => Y.isLocalRing y
  obtain ⟨U, hy, s, hs⟩ :=
    Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible (X := Y.toRingedSpace) M y
  refine ⟨U, hy, s, fun W h => ⟨hs W h, ?_⟩⟩
  let sW : GeneratorSections Y.toRingedSpace M W :=
    generatorRestrict M h (⟨s, hs⟩ : GeneratorSections Y.toRingedSpace M U)
  let t := lineFrameSpecialization e ‹_› sW
  have ht := t.property (i ⁻¹ᵁ W) le_rfl
  change Function.Bijective (fun a : Γ(X, i ⁻¹ᵁ W) =>
    (a • L.val.restrictₛₗ (homOfLE le_rfl).op t.val : Γ(L, i ⁻¹ᵁ W))) at ht
  rw [generator_restrict_self L _ t] at ht
  have hsW : sW.val = restrictSection h s := rfl
  rw [show t.val = fiberSection (lineFrameReduction e) W (restrictSection h s) from
    (lineFrameSpecialization_val e _ sW).trans (congrArg (fiberSection (lineFrameReduction e) W) hsW)]
    at ht
  exact ht

/-- The transition unit of the specialized frames is the reduction of the
transition unit of the lifted frames. -/
theorem lineFrameSpecialization_transition
    (e : (Scheme.Modules.pullback i).obj M ≅ L)
    (hM : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property M)
    {U : Y.Opens} (s t : GeneratorSections Y.toRingedSpace M U) :
    generatorRatioUnit L (i ⁻¹ᵁ U)
        (lineFrameSpecialization e hM s) (lineFrameSpecialization e hM t) =
      Units.map (i.app U).hom.toMonoidHom (generatorRatioUnit M U s t) := by
  exact (generatorRatioUnit_mapIso e _ (pullbackGenerator i M hM U s)
    (pullbackGenerator i M hM U t)).trans (generatorRatioUnit_pullbackGenerator i M hM U s t)

#print axioms lineFrameSpecialization_val
#print axioms exists_line_frame_and_fiber_frame
#print axioms lineFrameSpecialization_transition

end HartshorneC.WittCurve
