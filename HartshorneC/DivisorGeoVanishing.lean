module

public import HartshorneC.DivisorVanishingSmoothForm
public import HartshorneC.IncidenceCartierLocal

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf)

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A fixed smooth space curve has a uniform degree bound above which its
positive Cartier twist has vanishing first cohomology on every smooth
hypersurface of relative dimension two through it. -/
theorem exists_subsingleton_ext_unit_invertibleSheaf_of_smooth_curve
    (k : Type) [Field k] {Y : Scheme} [Nonempty Y]
    [HasExt.{0} (AlgebraicGeometry.Proj (polyGrading k 3)).Modules]
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion f]
    [SmoothOfRelativeDimension 1 (f ≫ projToSpecCoeff k 3)] :
    ∃ d₀ : ℕ, ∀ (d : ℕ) (_ : d₀ ≤ d) (q : polyGrading k 3 d)
      (_ : (q : MvPolynomial (Fin 4) k) ≠ 0),
      let S := (formZeroScheme k 3 d q).subscheme
      let i := (formZeroScheme k 3 d q).subschemeι
      let p := i ≫ projToSpecCoeff k 3
      ∀ [HasExt.{0} S.Modules] [SmoothOfRelativeDimension 2 p]
        (j : Y ⟶ S) [IsClosedImmersion j] (_ : j ≫ i = f),
        Subsingleton (Ext.{0} S.unitModule (invertibleSheaf j.ker) 1) := by
  obtain ⟨d₀, hd₀⟩ := exists_subsingleton_ext_unit_invertibleSheaf_of_smooth_form k f
  refine ⟨d₀, ?_⟩
  intro d hd q hq S i p hS hp j hj hji
  have : SmoothOfRelativeDimension 1 (j ≫ p) := by
    change SmoothOfRelativeDimension 1 (j ≫ i ≫ projToSpecCoeff k 3)
    rw [← Category.assoc, hji]
    infer_instance
  let : IsEffectiveCartierDivisor j.ker :=
    isEffectiveCartierDivisor_of_smooth_curve_closedImmersion p j
  exact hd₀ d hd q hq j hji

end HartshorneC
