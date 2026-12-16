module

public import HartshorneC.SmoothDimension
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors

namespace HartshorneC

/-- Over a field the topological local dimension of the fibre agrees with
that of the source at the corresponding point. -/
private theorem curveFibre_dimension_eq {k : Type} [Field k] {C : Scheme}
    (f : C ⟶ Spec (.of k)) (x : C) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = topologicalKrullDimAt C x := by
  have hpre : f ⁻¹' {f x} = Set.univ := by
    ext z
    change f z = f x ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
  let e : f.fiber (f x) ≃ₜ C :=
    (f.fiberHomeo (f x)).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ C))
  have he : e (f.asFiber x) = x := by
    simp [e, Scheme.Hom.asFiber]
    rfl
  simpa only [he] using topologicalKrullDimAt_eq_of_homeomorph e (f.asFiber x)

/-- A nonempty smooth irreducible Cartier member of a surface is a smooth
geometrically integral curve. -/
theorem smoothGeomIntegral_curve_of_cartier {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsIntegral X]
    (hdim : topologicalKrullDim X = (2 : WithBot ℕ∞))
    (C : X.IdealSheafData) (hC : IsEffectiveCartierDivisor C)
    [Smooth (C.subschemeι ≫ p)] [IrreducibleSpace C.subscheme] :
    SmoothOfRelativeDimension 1 (C.subschemeι ≫ p) ∧ GeometricallyIntegral (C.subschemeι ≫ p) := by
  let f := C.subschemeι ≫ p
  have hn : Nonempty C.subscheme := inferInstance
  have hdimC : topologicalKrullDim C.subscheme = (1 : WithBot ℕ∞) :=
    Stacks.Chow.topologicalKrullDim_subscheme_eq_of_isEffectiveCartierDivisor_field p C hC
      (d := 1) (by exact hdim)
  have hgeo : GeometricallyIrreducible f := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ f
  have hgred : GeometricallyReduced f := geometricallyReduced_of_smooth f
  refine ⟨Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f 1 fun x => ?_,
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f⟩
  rw [curveFibre_dimension_eq]
  exact (topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k _ f
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace C.subscheme) x).trans hdimC

#print axioms smoothGeomIntegral_curve_of_cartier

end HartshorneC
