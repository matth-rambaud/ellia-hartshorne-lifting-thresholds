module

public import HartshorneC.DivisorWittChartAlgebra
public import HartshorneC.DivisorWittFirstOrderMaps

/-! A coordinate-ratio difference coming from a source derivation preserves an image ideal. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.AlgebraicGeometry.ProjEulerSequence

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

variable {R A A₀ : Type u} [CommRing R] [CommRing A] [CommRing A₀]
  {red : A →+* A₀} (hr : ExactReductionByTwo red) (hs : Function.Surjective red)
  (i : Fin 4)

local notation "V" => AlgebraicGeometry.Proj.basicOpen (polyGrading R 3) (MvPolynomial.X i)
set_option quotPrecheck false in
local notation "B" => Γ(wittProjectiveSpace R, V)

/-- Lifted chart maps have equal kernels if their coefficients agree and their ratio
differences are twice the values of one relative source derivation. -/
theorem ker_eq_of_chart_ratio_difference (f g : B →+* A)
    (D : A₀ →+ A₀) (hD1 : D 1 = 0)
    (hD : ∀ x y, D (x * y) = x * D y + y * D x)
    (hC : ∀ r : R, f (wittChartEquiv R i (MvPolynomial.C r)) =
      g (wittChartEquiv R i (MvPolynomial.C r)))
    (hDC : ∀ r : R, D (red (g (wittChartEquiv R i (MvPolynomial.C r)))) = 0)
    (hX : ∀ j : Fin 4, f (chartFracSection R 3 i j) - g (chartFracSection R 3 i j) =
      twiceLift hr hs (D (red (g (chartFracSection R 3 i j))))) :
    RingHom.ker f = RingHom.ker g := by
  let d : B →+ A₀ := D.comp (red.comp g).toAddMonoidHom
  have hd1 : d 1 = 0 := by simpa [d] using hD1
  have hd (x y : B) : d (x * y) = red (g x) * d y + red (g y) * d x := by
    simpa [d] using hD (red (g x)) (red (g y))
  have he : f = perturbRingHom hr hs g d hd1 hd := by
    apply wittChartRingHom_ext R i
    · intro r
      change f _ = g _ + twiceLift hr hs (D (red (g (wittChartEquiv R i (MvPolynomial.C r)))))
      rw [hC, hDC, map_zero, add_zero]
    · intro j
      exact sub_eq_iff_eq_add'.mp (hX j)
  apply ker_eq_of_divided_difference_vanishes hr hs f g d
  · intro x
    rw [he]
    change g x + twiceLift hr hs (d x) - g x = twiceLift hr hs (d x)
    abel
  · intro x
    rw [he, reduce_perturbRingHom]
  · intro x hx
    dsimp [d]
    rw [he, reduce_perturbRingHom] at hx
    rw [hx, map_zero]

#print axioms ker_eq_of_chart_ratio_difference

end HartshorneC.WittCurve
