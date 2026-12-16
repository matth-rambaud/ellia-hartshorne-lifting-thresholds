module

public import HartshorneC.WittCoverProjective
public import StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Basic

/-! A row of lifted coordinates gives a projective morphism, with its ratios on any chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.AlgebraicGeometry.ProjEulerSequence
open Stacks.ProjGlobalSectionsAppTop

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of R))
  (c : Fin 4 → Γ(Z, ⊤)) {a : Fin 4} (hu : IsUnit (c a))

def wittRowEvalHom : MvPolynomial (Fin 4) R →+* Γ(Z, ⊤) :=
  MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom c

private theorem wittRowEvalHom_X (j : Fin 4) : wittRowEvalHom p c (MvPolynomial.X j) = c j :=
  MvPolynomial.eval₂Hom_X' _ _ _

include hu in
theorem wittRowEvalHom_irrelevant :
    (HomogeneousIdeal.irrelevant (polyGrading R 3)).toIdeal.map (wittRowEvalHom p c) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ _ hu
  rw [← wittRowEvalHom_X p c a]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (X_mem_one R 3 a)

/-- A row of coordinates with an invertible entry defines a projective morphism. -/
def projectiveMapOfCoordinateRow : Z ⟶ wittProjectiveSpace R :=
  AlgebraicGeometry.Proj.fromOfGlobalSections (polyGrading R 3) (wittRowEvalHom p c)
    (wittRowEvalHom_irrelevant p c hu)

@[reassoc] theorem projectiveMapOfCoordinateRow_comp_structure :
    projectiveMapOfCoordinateRow p c hu ≫ wittProjectiveStructure R = p := by
  rw [projectiveMapOfCoordinateRow, wittProjectiveStructure, projToSpecCoeff,
    AlgebraicGeometry.Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rw [Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap (polyGrading R 3)]
  have he : ((wittRowEvalHom p c).comp
      (algebraMap (polyGrading R 3 0) (MvPolynomial (Fin 4) R))).comp
      (algebraMap R (polyGrading R 3 0)) = ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply]
    change wittRowEvalHom p c ((algebraMap R (polyGrading R 3 0) r :
      polyGrading R 3 0) : MvPolynomial (Fin 4) R) = _
    rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq,
      wittRowEvalHom, MvPolynomial.eval₂Hom_C]
  rw [he, CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

@[simp] theorem projectiveMapOfCoordinateRow_preimage_chart (j : Fin 4) :
    projectiveMapOfCoordinateRow p c hu ⁻¹ᵁ wittCoordinateOpen R j = Z.basicOpen (c j) :=
  (AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen (polyGrading R 3)
    (wittRowEvalHom p c) (wittRowEvalHom_irrelevant p c hu) Nat.one_pos (X_mem_one R 3 j)).trans
      (congrArg Z.basicOpen (wittRowEvalHom_X p c j))

/-- The projective ratio multiplied by its denominator gives the numerator on every open
that maps into its chart. -/
theorem projectiveMapOfCoordinateRow_ratio_mul (j l : Fin 4) {W : Z.Opens}
    (hW : W ≤ projectiveMapOfCoordinateRow p c hu ⁻¹ᵁ wittCoordinateOpen R j) :
    ((projectiveMapOfCoordinateRow p c hu).appLE (wittCoordinateOpen R j) W hW
      (chartFracSection R 3 j l)) *
        (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (c j) =
      (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (c l) := by
  let f := wittRowEvalHom p c
  have hf := wittRowEvalHom_irrelevant p c hu
  have he (k : Fin 4) : f (MvPolynomial.X k) = c k := wittRowEvalHom_X p c k
  have hV : W ≤ Z.basicOpen (f (MvPolynomial.X j)) := by
    rw [he, ← projectiveMapOfCoordinateRow_preimage_chart p c hu]
    exact hW
  rw [chartFracSection_eq_awayToSection]
  let D := wittCoordinateOpen R j
  let V := Z.basicOpen (f (MvPolynomial.X j))
  let g := projectiveMapOfCoordinateRow p c hu
  let z := Stacks.ProjectiveSpaceChartRatio.coordFracAt R 3 j l
  let t := (AlgebraicGeometry.Proj.awayToSection (polyGrading R 3) (MvPolynomial.X j)).hom z
  have hpre : g ⁻¹ᵁ D = V :=
    AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen _ f hf
      Nat.one_pos (X_mem_one R 3 j)
  have heq : g.appLE D V hpre.ge t = projAwayHom (polyGrading R 3) f z := by
    have h1 := topIso_inv_resLE_appTop g (U := D) (V := V) hpre.ge
    have hr : g.resLE D V hpre.ge =
        AlgebraicGeometry.Proj.toBasicOpenOfGlobalSections (polyGrading R 3) f rfl
          Nat.one_pos (X_mem_one R 3 j) :=
      AlgebraicGeometry.Proj.fromOfGlobalSections_resLE _ f hf Nat.one_pos (X_mem_one R 3 j)
    rw [hr] at h1
    have h2 := toBasicOpenOfGlobalSections_appTop (polyGrading R 3) f
      Nat.one_pos (X_mem_one R 3 j)
    have h3 := (congrArg (fun k => (AlgebraicGeometry.Proj.basicOpenIsoAway (polyGrading R 3)
      (MvPolynomial.X j) (X_mem_one R 3 j) Nat.one_pos).hom ≫ k) h1).symm.trans h2
    have h5 := (cancel_mono V.topIso.inv).mp ((Category.assoc _ _ _).trans h3)
    exact ConcreteCategory.congr_hom h5 z
  have hh : g.appLE D W hW t =
      (Z.presheaf.map (homOfLE hV).op).hom (projAwayHom (polyGrading R 3) f z) := by
    have hh := ConcreteCategory.congr_hom (Scheme.Hom.appLE_map g hpre.ge (homOfLE hV).op) t
    rw [ConcreteCategory.comp_apply, heq] at hh
    exact hh.symm
  have hunit := isUnit_resTop_basicOpen (f (MvPolynomial.X j))
  rw [hh]
  change ((Z.presheaf.map (homOfLE hV).op).hom
    (projAwayHom (polyGrading R 3) f
      (HomogeneousLocalization.Away.mk (polyGrading R 3) (X_mem_one R 3 j)
        1 (MvPolynomial.X l) (X_mem_smul R 3 l)))) * _ = _
  rw [projAwayHom_apply_mk_of_mul_eq_one _ _ _ _ _ _ hunit.unit.mul_inv, pow_one, map_mul]
  have hres (b : Γ(Z, ⊤)) :
      (Z.presheaf.map (homOfLE hV).op).hom (resTop (Z.basicOpen (f (MvPolynomial.X j))) b) =
        (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom b := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hv := congrArg (Z.presheaf.map (homOfLE hV).op).hom hunit.unit.mul_inv
  rw [map_mul, map_one] at hv
  change ((Z.presheaf.map (homOfLE hV).op).hom
    (resTop (Z.basicOpen (f (MvPolynomial.X j))) (f (MvPolynomial.X j)))) * _ = 1 at hv
  rw [hres] at hv
  let r := (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
  let v := (Z.presheaf.map (homOfLE hV).op).hom ↑hunit.unit⁻¹
  have huv : r (c j) * v = 1 :=
    (congrArg (fun b => r b * v) (he j)).symm.trans hv
  rw [hres, he l]
  change r (c l) * v * r (c j) = r (c l)
  rw [mul_assoc, mul_comm v, huv, mul_one]

#print axioms projectiveMapOfCoordinateRow_comp_structure
#print axioms projectiveMapOfCoordinateRow_ratio_mul

end HartshorneC.WittCurve
