module

public import HartshorneC.DivisorWittEulerChart
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic

/-! The normalized affine coordinates as generators of the ring of
sections on a projective chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

variable (R : Type u) [CommRing R] (i : Fin 4)

local notation "V" => AlgebraicGeometry.Proj.basicOpen (polyGrading R 3) (MvPolynomial.X i)
set_option quotPrecheck false in
local notation "A" => Γ(wittProjectiveSpace R, V)

/-- The polynomial presentation with one variable for each coordinate
other than the pivot. -/
def wittChartEquiv : MvPolynomial {j : Fin 4 // j ≠ i} R ≃+* A :=
  (RingEquiv.ofBijective (chartHom R 3 i) ⟨chartHom_injective R 3 i, chartHom_surjective R 3 i⟩).trans
    ((AlgebraicGeometry.Proj.basicOpenIsoAway (polyGrading R 3) (MvPolynomial.X i)
      (X_mem_one R 3 i) Nat.one_pos).commRingCatIsoToRingEquiv)

theorem chartFracSection_eq_awayToSection (j : Fin 4) :
    (chartFracSection R 3 i j : A) =
      (AlgebraicGeometry.Proj.awayToSection (polyGrading R 3) (MvPolynomial.X i)).hom
        (Stacks.ProjectiveSpaceChartRatio.coordFracAt R 3 i j) := by
  refine Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ ?_)
  rw [chartFracSection_val]
  let b : polyGrading R 3 (1 • 1) := ⟨MvPolynomial.X j, X_mem_smul R 3 j⟩
  have he := AlgebraicGeometry.ProjectiveSpectrum.Proj.val_chartFraction_apply
    (polyGrading R 3) (X_mem_one R 3 i) 1 b x
  exact (he.trans (by simp [b])).symm

@[simp] theorem chartFracSection_self : (chartFracSection R 3 i i : A) = 1 := by
  rw [chartFracSection_eq_awayToSection]
  have h : Stacks.ProjectiveSpaceChartRatio.coordFracAt R 3 i i = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [Stacks.ProjectiveSpaceChartRatio.coordFracAt,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one, ← Localization.mk_one]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))
  rw [h, map_one]

@[simp] theorem wittChartEquiv_X (j : {j : Fin 4 // j ≠ i}) :
    wittChartEquiv R i (MvPolynomial.X j) = chartFracSection R 3 i j.val := by
  change (AlgebraicGeometry.Proj.basicOpenIsoAway (polyGrading R 3) (MvPolynomial.X i)
    (X_mem_one R 3 i) Nat.one_pos).hom (chartHom R 3 i (MvPolynomial.X j)) = _
  rw [chartHom_X, AlgebraicGeometry.Proj.basicOpenIsoAway_hom, chartFracSection_eq_awayToSection]
  rfl

@[simp] theorem wittChartEquiv_C (a : R) :
    wittChartEquiv R i (MvPolynomial.C a) =
      ((wittProjectiveStructure R).appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (.of R)).inv.hom a) := by
  change (AlgebraicGeometry.Proj.basicOpenIsoAway (polyGrading R 3) (MvPolynomial.X i)
    (X_mem_one R 3 i) Nat.one_pos).hom (chartHom R 3 i (MvPolynomial.C a)) = _
  rw [chartHom_C, AlgebraicGeometry.Proj.basicOpenIsoAway_hom]
  exact (Stacks.ProjectiveSpaceChartRatio.appLE_coeffToAway_projToSpecCoeff R 3 i le_top a).symm

/-- Two homomorphisms out of the affine chart agree if they agree on the
base coefficients and the normalized chart ratios. -/
theorem wittChartRingHom_ext {S : Type u} [CommRing S] (f g : A →+* S)
    (hC : ∀ a : R, f (wittChartEquiv R i (MvPolynomial.C a)) =
      g (wittChartEquiv R i (MvPolynomial.C a)))
    (hX : ∀ j : Fin 4, f (chartFracSection R 3 i j) = g (chartFracSection R 3 i j)) :
    f = g := by
  have he : f.comp (wittChartEquiv R i).toRingHom = g.comp (wittChartEquiv R i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · exact hC
    · intro j
      change f (wittChartEquiv R i (MvPolynomial.X j)) =
        g (wittChartEquiv R i (MvPolynomial.X j))
      rw [wittChartEquiv_X]
      exact hX j.val
  ext a
  obtain ⟨b, rfl⟩ := (wittChartEquiv R i).surjective a
  exact DFunLike.congr_fun he b

#print axioms wittChartRingHom_ext

end HartshorneC.WittCurve
