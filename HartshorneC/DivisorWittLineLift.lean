module

public import HartshorneC.DivisorWittArtinian
public import HartshorneC.SmoothDimension
public import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PicardRestrictionPullback
public import StacksFrontier.AlgebraicGeometry.Properties.Constructible
public import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothScheme
public import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
public import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.SpectralSpacesCoefficientUniverse

/-! The Picard obstruction to lifting the coordinate line bundle vanishes on
a curve, by degree-two cohomological vanishing. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Picard Stacks.Thickenings Stacks.PuncturedSpectrumPicard

namespace HartshorneC.WittCurve

universe u

variable {X Y : Scheme.{u}} (i : X ⟶ Y)

open Stacks.SheafOfModules in
/-- Every invertible sheaf on the special fibre of a first-order thickening
of a spectral scheme of dimension at most one lifts to the thickening. -/
theorem exists_line_lift_of_firstOrderThickening [SpectralSpace X]
    (hdim : topologicalKrullDim X ≤ 1) (hi : IsFirstOrderThickening i)
    (L : X.Modules) (hL : IsInvertible X.presheaf X.ringCatIsSheaf L) :
    ∃ M : Y.Modules, IsInvertible Y.presheaf Y.ringCatIsSheaf M ∧
      Nonempty ((Scheme.Modules.pullback i).obj M ≅ L) := by
  let : HasExt.{u} (TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)) :=
    Stacks.Thickenings.hasExtAbelianSheaf (TopCat.of X)
  have h2 : ∀ a : Sheaf.H.{u} (idealAddSheafOnSub i) 2, a = 0 := by
    have h := Stacks.CohomologyVanishing.subsingleton_sheafH_of_topologicalKrullDim_le
      1 X inferInstance inferInstance (idealAddSheafOnSub i) 2 hdim (by decide)
    exact fun a => h.elim a 0
  obtain ⟨c, hc⟩ := surjective_schemePullbackClass_of_forall_eq_zero i hi h2 (X.picardClass L hL)
  let M := picardRepresentative Y.toRingedSpace c
  have hp : IsInvertible X.presheaf X.ringCatIsSheaf ((Scheme.Modules.pullback i).obj M.obj) :=
    Stacks.RingedSpace.modulePullback_isInvertible_of i.toLRSHom.toShHom M.obj M.property
  exact ⟨M.obj, M.property, (X.picardClass_eq_iff _ _ hp hL).mp hc⟩

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]

/-- Every Witt special-fibre inclusion is a first-order thickening. -/
theorem isFirstOrderThickening_witt_fibre
    {p : Y ⟶ Spec (.of (FirstWitt k))} {p₀ : X ⟶ Spec (.of k)}
    (h : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom (wittTwoReduction k)))) :
    IsFirstOrderThickening i := by
  apply isFirstOrderThickening_of_isPullback h
  apply Stacks.Smooth.isFirstOrderThickening_specMap _ (wittTwoReduction_surjective k)
  change RingHom.ker (wittTwoReduction k) ^ 2 = ⊥
  rw [wittTwoReduction_ker, Ideal.span_singleton_pow, pow_two,
    (exact_reduction_truncated_witt k).two_mul_two_eq_zero, Ideal.span_singleton_zero]

open Stacks.SheafOfModules in
/-- The coordinate bundle of a proper smooth curve and any other invertible
sheaf on it lift to every chosen abstract first Witt lift. -/
theorem exists_line_lift_of_witt_fibre [SpectralSpace X] [Nonempty X]
    {p : Y ⟶ Spec (.of (FirstWitt k))} {p₀ : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 p₀]
    (h : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    (L : X.Modules) (hL : IsInvertible X.presheaf X.ringCatIsSheaf L) :
    ∃ M : Y.Modules, IsInvertible Y.presheaf Y.ringCatIsSheaf M ∧
      Nonempty ((Scheme.Modules.pullback i).obj M ≅ L) :=
  exists_line_lift_of_firstOrderThickening i (HartshorneC.smooth_dimension 1 p₀).le
    (isFirstOrderThickening_witt_fibre i h) L hL

#print axioms exists_line_lift_of_witt_fibre

end HartshorneC.WittCurve
