module

public import HartshorneC.OddEquationLift
public import HartshorneC.OddIdealVanishing
public import HartshorneC.DivisorOddDifferentialSupport
public import HartshorneC.PinchOddEquationCartier

/-! A condition on the equation differential along the cokernel support
suffices to split the conormal comparison after a cohomology vanishing. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry.Scheme.Hom Stacks.ConormalSequenceRight Stacks.Divisors

namespace HartshorneC.OddSplit

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem split_of_jets {X Y S : Scheme.{u}} [HasExt.{u} X.Modules] [IsLocallyNoetherian S] [IsLocallyNoetherian X]
    (f : X ⟶ Y) (p : Y ⟶ S) [LocallyOfFiniteType (f ≫ p)] [LocallyOfFiniteType p]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (nabla : ModuleConnection (f ≫ p) L) (e : invertibleSheaf' D ≅ L)
    (j : D.subscheme ⟶ Y) [IsClosedImmersion j] (comm : D.subschemeι ≫ f = j)
    (hC : Smooth (D.subschemeι ≫ (f ≫ p)))
    [(cokernel (projectionDifferential f p)).IsCoherent]
    (I : X.IdealSheafData) (hI : I ≤ annihilatorIdeal (cokernel (projectionDifferential f p)))
    (hjet : (Scheme.Modules.pullback I.subschemeι).map
      (PinchOdd.cartierEquationDifferential (f ≫ p) D L nabla e.symm) = 0)
    (hv : Subsingleton (Ext.{u} X.unitModule (idealTensor (kernel (projectionDifferential f p)) L) 1)) :
    ∃ σ : closedConormal D.subschemeι ⟶ closedConormal j,
      σ ≫ specialConormalComparison D.subschemeι j f comm = 𝟙 _ := by
  let α := PinchOdd.cartierEquationDifferential (f ≫ p) D L nabla e.symm
  refine split_of_surface_differential D.subschemeι j f comm p hC α ?_ ?_
    (ideal_ext_one_of_twist D e _ hv)
  · exact pullback_eq_conormal_of_equation D.subschemeι (f ≫ p) α
      (PinchOdd.cartierEquationDifferential_restrict (f ≫ p) D L nabla e.symm)
  · apply comp_cokernel_π_eq_zero_of_pullback_subscheme_of_le_annihilator _ α I hI
    rw [Functor.map_comp, show (Scheme.Modules.pullback I.subschemeι).map α = 0 from hjet, zero_comp]

#print axioms split_of_jets

end HartshorneC.OddSplit
