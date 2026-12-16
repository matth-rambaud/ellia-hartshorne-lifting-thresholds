module

public import HartshorneC.PinchOddConnectionTensor
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf

/-! The connection on an invertible module gives a dual connection on its divisor ideal. -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory Opposite TopologicalSpace
open Stacks.SheafOfModules
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace HartshorneC.PinchOdd

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable {X S : Scheme.{u}} (p : X ⟶ S)

private abbrev Basis (L : X.Modules) (U : X.Opens) :=
  DualBasisOne X.sheaf.obj (structureSheafRing X.toRingedSpace).property L U

private abbrev Gen (L : X.Modules) (U : X.Opens) :=
  GeneratorSections X.toRingedSpace L U

private def dualBasisGenerator {L : X.Modules} {U : X.Opens} (b : Basis L U) : Gen L U :=
  ⟨dualBasisSection L b, fun V h => by
    let b' := b.restrict (homOfLE h)
    change Function.Bijective (fun a : Γ(X, V) => a • dualBasisSection L b')
    refine ⟨fun a c hac => ?_, fun s => ⟨_, smul_dualBasisSection b' s⟩⟩
    exact (evalAt_smul_dualBasisSection b' a).symm.trans
      ((congrArg (evalAt L (dualBasisCoord L b')) hac).trans
        (evalAt_smul_dualBasisSection b' c))⟩

private def dualCoordinateGenerator {L : X.Modules} {U : X.Opens} (b : Basis L U) :
    Gen (dualSheaf L) U :=
  ⟨dualBasisCoord L b, fun V h => by
    let b' := b.restrict (homOfLE h)
    change Function.Bijective (fun a : Γ(X, V) => a • dualBasisCoord L b')
    have hcoord (a : Γ(X, V)) :
        evalAt L (a • dualBasisCoord L b') (dualBasisSection L b') = a := by
      rw [evalAt_smul, evalAt_dualBasisSection, smul_eq_mul, mul_one]
    exact ⟨fun a c hac => (hcoord a).symm.trans
      ((congrArg (fun z => evalAt L z (dualBasisSection L b')) hac).trans (hcoord c)),
      fun t => ⟨_, smul_dualBasisCoord b' t⟩⟩⟩

private theorem dualBasisGenerator_restrict {L : X.Modules} {U V : X.Opens}
    (b : Basis L U) (h : V ≤ U) :
    generatorRestrict L h (dualBasisGenerator b) = dualBasisGenerator (b.restrict (homOfLE h)) :=
  Subtype.ext rfl

private theorem dualCoordinateGenerator_restrict {L : X.Modules} {U V : X.Opens}
    (b : Basis L U) (h : V ≤ U) :
    generatorRestrict (dualSheaf L) h (dualCoordinateGenerator b) =
      dualCoordinateGenerator (b.restrict (homOfLE h)) :=
  Subtype.ext rfl

private theorem dualCoordinate_transition {L : X.Modules} {U : X.Opens} (b c : Basis L U) :
    generatorRatioUnit (dualSheaf L) U (dualCoordinateGenerator b) (dualCoordinateGenerator c) =
      (generatorRatioUnit L U (dualBasisGenerator b) (dualBasisGenerator c))⁻¹ := by
  let g : Γ(X, U)ˣ := generatorRatioUnit L U (dualBasisGenerator b) (dualBasisGenerator c)
  have he : dualBasisSection L c = g.val • dualBasisSection L b := by
    change (dualBasisGenerator c).val = (generatorRatioUnit L U
      (dualBasisGenerator b) (dualBasisGenerator c)).val • (dualBasisGenerator b).val
    rw [generatorRatioUnit_val]
    exact generatorRatio_spec L U (dualBasisGenerator b) (dualBasisGenerator c)
  apply generatorRatioUnit_eq
  change dualBasisCoord L c = (g⁻¹).val • dualBasisCoord L b
  apply injective_evalAt_dualBasisSection b
  have hec : g.val * evalAt L (dualBasisCoord L c) (dualBasisSection L b) = 1 := by
    rw [← smul_eq_mul, ← evalAt_smul_right, ← he, evalAt_dualBasisSection]
  calc
    evalAt L (dualBasisCoord L c) (dualBasisSection L b) =
        (g⁻¹).val * (g.val * evalAt L (dualBasisCoord L c) (dualBasisSection L b)) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (g⁻¹).val := by rw [hec, mul_one]
    _ = _ := by
      change (g⁻¹).val = evalAt L ((g⁻¹).val • dualBasisCoord L b) (dualBasisSection L b)
      rw [evalAt_smul, evalAt_dualBasisSection, smul_eq_mul, mul_one]

/-- The dual connection of an invertible module, transported along any specified
isomorphism from its dual. -/
def dualConnectionOfIso (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (nabla : ModuleConnection p L) {M : X.Modules} (e : dualSheaf L ≅ M) :
    ModuleConnection p M := by
  classical
  choose U hx basis using exists_dualBasisOne_of_isInvertible L
  let a (x : X) := dualBasisGenerator (basis x).some
  let b (x : X) := dualCoordinateGenerator (basis x).some
  have hU : iSup U = ⊤ := top_unique fun _ _ => Opens.mem_iSup.mpr ⟨_, hx _⟩
  refine connectionOfInverseTransitions p nabla U hU a
    (fun x => generatorMapIso e (U x) (b x)) ?_
  intro x y
  rw [← generatorMapIso_restrict, ← generatorMapIso_restrict, generatorRatioUnit_mapIso]
  unfold a b
  rw [dualBasisGenerator_restrict, dualBasisGenerator_restrict,
    dualCoordinateGenerator_restrict, dualCoordinateGenerator_restrict, dualCoordinate_transition]

/-- The transported dual connection has the negative connection form on
the image of the dual generator of each chosen primal frame. -/
theorem dualConnectionOfIso_localFrames (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (nabla : ModuleConnection p L) :
    ∃ (U : X → X.Opens) (b : ∀ x, DualBasisOne X.sheaf.obj (structureSheafRing X.toRingedSpace).property L (U x))
      (ω : ∀ x, (relativeDifferentials p).val.obj (op (U x))),
      (∀ x, x ∈ U x) ∧
        (∀ x, nabla.d (op (U x)) (dualBasisSection L (b x)) =
          connectionTmul p L (op (U x)) (dualBasisSection L (b x)) (ω x)) ∧
        ∀ {M : X.Modules} (e : dualSheaf L ≅ M) (x : X),
          (dualConnectionOfIso p L nabla e).d (op (U x))
            (e.hom.app (U x) (dualBasisCoord L (b x))) =
              connectionTmul p M (op (U x)) (e.hom.app (U x) (dualBasisCoord L (b x))) (-ω x) := by
  classical
  let U (y : X) := (exists_dualBasisOne_of_isInvertible L y).choose
  have hx (y : X) : y ∈ U y := (exists_dualBasisOne_of_isInvertible L y).choose_spec.1
  let basis (y : X) := (exists_dualBasisOne_of_isInvertible L y).choose_spec.2
  let a (y : X) := dualBasisGenerator (basis y).some
  let b (y : X) := dualCoordinateGenerator (basis y).some
  have hU : iSup U = ⊤ := top_unique fun _ _ => Opens.mem_iSup.mpr ⟨_, hx _⟩
  refine ⟨U, fun x => (basis x).some, fun x => generatorConnectionForm p nabla (a x),
    hx, fun x => generatorConnectionForm_spec p nabla (a x), ?_⟩
  intro M e x
  have ht (i j : X) : generatorRatioUnit M (U i ⊓ U j)
      (generatorRestrict M inf_le_left (generatorMapIso e (U i) (b i)))
      (generatorRestrict M inf_le_right (generatorMapIso e (U j) (b j))) =
      (generatorRatioUnit L (U i ⊓ U j)
        (generatorRestrict L inf_le_left (a i)) (generatorRestrict L inf_le_right (a j)))⁻¹ := by
    rw [← generatorMapIso_restrict, ← generatorMapIso_restrict, generatorRatioUnit_mapIso]
    unfold a b
    rw [dualBasisGenerator_restrict, dualBasisGenerator_restrict,
      dualCoordinateGenerator_restrict, dualCoordinateGenerator_restrict, dualCoordinate_transition]
  exact inverseTransitionConnection_generator_forms p nabla U hU a
    (fun y => generatorMapIso e (U y) (b y)) ht x

#print axioms dualConnectionOfIso_localFrames

/-- The basis section and its dual coordinate give generators, including
after transporting the latter by an isomorphism. -/
theorem dualBasisSection_generator {L : X.Modules} {U : X.Opens}
    (b : DualBasisOne X.sheaf.obj (structureSheafRing X.toRingedSpace).property L U) :
    ∃ a : GeneratorSections X.toRingedSpace L U, a.val = dualBasisSection L b :=
  ⟨dualBasisGenerator b, rfl⟩

theorem dualBasisCoord_generator_mapIso {L M : X.Modules} {U : X.Opens}
    (b : DualBasisOne X.sheaf.obj (structureSheafRing X.toRingedSpace).property L U)
    (e : dualSheaf L ≅ M) :
    ∃ a : GeneratorSections X.toRingedSpace M U, a.val = e.hom.app U (dualBasisCoord L b) :=
  ⟨generatorMapIso e U (dualCoordinateGenerator b), rfl⟩

/-- The ideal of the zero scheme of a regular section carries the dual connection. -/
def regularSectionIdealConnection (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (nabla : ModuleConnection p L) (s : Γ(L, ⊤))
    (hreg : ∀ U : X.Opens, Function.Injective fun r : Γ(X, U) =>
      r • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) :
    ModuleConnection p (Stacks.ClosedImmersion.idealSheaf
      (AlgebraicGeometry.zeroScheme X L s).subschemeι.toLRSHom.toShHom) := by
  letI := isIso_zeroSchemeIdealModuleHom L s hreg
  exact dualConnectionOfIso p L nabla (asIso (zeroSchemeIdealModuleHom L s))

/-- An invertible module identified with the sheaf of an effective Cartier divisor
gives a dual connection on the ideal of that divisor. -/
def cartierIdealConnection (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (nabla : ModuleConnection p L) (e : L ≅ Stacks.Divisors.divisorSheaf D) :
    ModuleConnection p (Stacks.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom) := by
  let I : X.Modules := Stacks.Divisors.negativeTwist' D
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property I :=
    Stacks.Divisors.isInvertible_negativeTwist D
  letI := isIso_toDoubleDual_of_isInvertible I
  exact dualConnectionOfIso p L nabla ((dualMapIso e).symm ≪≫ (asIso (toDoubleDual I)).symm)

/-- The Cartier-ideal connection is the dual connection transported by
the canonical double-dual identification of the ideal. -/
theorem cartierIdealConnection_eq_dualConnectionOfIso
    (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (nabla : ModuleConnection p L) (e : L ≅ Stacks.Divisors.divisorSheaf D) :
    let I : X.Modules := Stacks.Divisors.negativeTwist' D
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property I :=
      Stacks.Divisors.isInvertible_negativeTwist D
    letI := isIso_toDoubleDual_of_isInvertible I
    cartierIdealConnection p D L nabla e =
      dualConnectionOfIso p L nabla ((dualMapIso e).symm ≪≫ (asIso (toDoubleDual I)).symm) := by
  unfold cartierIdealConnection
  exact Eq.trans (Eq.refl _) (Eq.refl _)

#print axioms dualConnectionOfIso
#print axioms regularSectionIdealConnection
#print axioms cartierIdealConnection

end HartshorneC.PinchOdd
