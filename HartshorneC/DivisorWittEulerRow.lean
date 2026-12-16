module

public import HartshorneC.DivisorWittEuler
public import HartshorneC.DivisorWittCechCarry

/-! The Euler annihilator of the coordinate row is a consequence of the
actual dual Euler sequence. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.ConormalSequenceRight
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart

namespace HartshorneC.WittCurve

universe u

variable {X : Scheme.{u}} {F G : X.Modules}

private def dualMapAdd : (F ⟶ G) →+ (dualSheaf G ⟶ dualSheaf F) where
  toFun := dualMap
  map_zero' := by
    apply hom_ext_dualSheaf
    intro W t V x
    rw [dualPairing_dualMap]
    change (t.app (op V)).hom 0 = 0
    exact map_zero _
  map_add' f g := by
    apply hom_ext_dualSheaf
    intro W t V x
    rw [dualPairing_dualMap]
    change (t.app (op V)).hom (f.app V.left x + g.app V.left x) =
      (t.app (op V)).hom (f.app V.left x) + (t.app (op V)).hom (g.app V.left x)
    exact map_add _ _ _

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] twistMinusOneFamily

variable (R : Type u) [CommRing R]

/-- Multiplication by one homogeneous coordinate from the inverse twist
to the unit module. -/
abbrev coordinateContraction (j : Fin 4) :
    (twistMinusOneFamily R 3 j : (wittProjectiveSpace R).Modules) ⟶ eulerQuotient R :=
  contraction R 3 j ≫ (twistingSheafZeroIsoUnit (polyGrading R 3)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem eulerOut_eq_sum :
    eulerOut R = ∑ j : Fin 4, eulerProj R j ≫ coordinateContraction R j := by
  let f := twistMinusOneFamily R 3
  change eulerSurjection R 3 = ∑ j : Fin 4, biproduct.π f j ≫
    contraction R 3 j ≫ (twistingSheafZeroIsoUnit (polyGrading R 3)).hom
  simp_rw [← Category.assoc]
  rw [eulerSurjection, eulerContraction, ← Preadditive.sum_comp]
  congr 1
  apply biproduct.hom_ext'
  intro j
  rw [biproduct.ι_desc, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc, biproduct.ι_π_self, Category.id_comp]
  · intro l _ hl
    rw [← Category.assoc, biproduct.ι_π_ne _ (Ne.symm hl), zero_comp]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

variable {R} (i : X ⟶ wittProjectiveSpace R)

/-- Dual homogeneous coordinate sections, viewed as morphisms from the
dual of the pulled back unit module to the coordinate line. -/
def coordinateScale (j : Fin 4) :
    dualSheaf ((Scheme.Modules.pullback i).obj (eulerQuotient R)) ⟶ coordinateLine i :=
  dualMap ((Scheme.Modules.pullback i).map (coordinateContraction R j))

variable [IsImmersion i] [Smooth (i ≫ wittProjectiveStructure R)]

set_option backward.isDefEq.respectTransparency false in
/-- Applying the four normal coordinate projections to the four
homogeneous coordinate sections gives zero when summed. -/
theorem sum_coordinateNormalProjection_comp_scale :
    ∑ j : Fin 4, coordinateScale i j ≫ coordinateNormalProjection i j = 0 := by
  have he : dualMap ((Scheme.Modules.pullback i).map (eulerOut R)) =
      ∑ j : Fin 4, dualMap ((Scheme.Modules.pullback i).map (coordinateContraction R j)) ≫
        dualMap ((Scheme.Modules.pullback i).map (eulerProj R j)) := by
    rw [eulerOut_eq_sum, Functor.map_sum]
    change dualMapAdd _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change dualMap ((Scheme.Modules.pullback i).map (eulerProj R j ≫ coordinateContraction R j)) = _
    erw [Functor.map_comp]
    exact dualMap_comp _ _
  have hz := normalFromCoordinates_annihilates_scale i
  have he' := congrArg (fun f => f ≫ tangentFromCoordinates i ≫
    (normalSequence i (wittProjectiveStructure R)).g) he
  rw [hz, Preadditive.sum_comp] at he'
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans he'.symm
  simp only [coordinateScale, coordinateNormalProjection, coordinateTangentProjection, Category.assoc]

/-- In a line-bundle frame and a differential frame, the coordinate row
and the coefficients of a normal test are orthogonal. -/
theorem dot_coordinate_normal_test {U : X.Opens} {M : X.Modules}
    (t : (normalSequence i (wittProjectiveStructure R)).X₃ ⟶ M)
    (u : Γ(dualSheaf ((Scheme.Modules.pullback i).obj (eulerQuotient R)), U))
    (ℓ : Γ(coordinateLine i, U)) (dz : Γ(M, U)) (f g : Fin 4 → Γ(X, U))
    (hf : ∀ j, (coordinateScale i j).app U u = f j • ℓ)
    (hg : ∀ j, (coordinateNormalProjection i j ≫ t).app U ℓ = g j • dz) :
    dot f g • dz = 0 := by
  have hs : ∑ j : Fin 4, (coordinateNormalProjection i j ≫ t).app U (f j • ℓ) = 0 := by
    let ev : (dualSheaf ((Scheme.Modules.pullback i).obj (eulerQuotient R)) ⟶ M) →+ Γ(M, U) :=
      { toFun := fun m => m.app U u
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hz := congrArg ev (congrArg (· ≫ t) (sum_coordinateNormalProjection_comp_scale i))
    rw [Preadditive.sum_comp, zero_comp, map_sum, map_zero] at hz
    exact (Finset.sum_congr rfl (fun j _ => congrArg
      (fun x => (coordinateNormalProjection i j ≫ t).app U x) (hf j).symm)).trans hz
  have hr (j : Fin 4) : (coordinateNormalProjection i j ≫ t).app U (f j • ℓ) =
      (f j * g j) • dz := by
    rw [Scheme.Modules.Hom.app_smul, hg, smul_smul]
  have hdot : dot f g = ∑ j, f j * g j := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change dot f g = f 0 * g 0 + (f 1 * g 1 + (f 2 * g 2 + f 3 * g 3))
    unfold dot
    ring
  simpa only [hr, ← Finset.sum_smul, ← hdot] using hs

#print axioms sum_coordinateNormalProjection_comp_scale
#print axioms dot_coordinate_normal_test

end HartshorneC.WittCurve
