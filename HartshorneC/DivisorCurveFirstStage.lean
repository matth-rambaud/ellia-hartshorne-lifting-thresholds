module

public import HartshorneC.DivisorCurveAmbient
public import HartshorneC.DivisorCurveDual
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
open Stacks.ProjectiveCohomology (polyGrading projModelToSpec)
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf negativeTwist)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a fixed residual divisor class, every sufficiently large positive
Cartier twist inside the hypersurface has vanishing twisted ambient ideal
cohomology. Consequently its restriction map on the ambient twist is onto. -/
theorem exists_curve_firstStage_restriction
    (k : Type u) [Field k] (r : ℕ) (hr : 1 < r) {S : Scheme.{u}}
    [HasExt.{u} S.Modules] [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k r)).Modules]
    (p : S ⟶ Spec (.of k)) [IsProper p] (hCM : IsCohenMacaulay S)
    (hequi : TopologicalSpace.Equidimensional S) (hdim : topologicalKrullDim S = 2)
    (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k r)) [IsClosedImmersion i]
    (M : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property M]
    (b e : ℤ) (principal : immersionIdeal i ≅ twistingSheaf (polyGrading k r) b) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ (D : S.IdealSheafData) [IsEffectiveCartierDivisor D],
      (invertibleSheaf D ≅ idealTensor M (curveTwist i n)) →
      Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading k r)).unitModule
        (idealTensor (immersionIdeal (D.subschemeι ≫ i)) (twistingSheaf (polyGrading k r) e)) 1) ∧
      Function.Surjective (pullbackGlobalSections (D.subschemeι ≫ i) (twistingSheaf (polyGrading k r) e)) := by
  obtain ⟨n₀, hn₀⟩ := exists_subsingleton_ext_unit_curveIdeal_twist p i hCM hequi hdim M e
  refine ⟨n₀, ?_⟩
  intro n hn D hD hpos
  have hv : Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal D.subschemeι) (curveTwist i e)) 1) :=
    hn₀ n hn D hpos
  exact ⟨subsingleton_ext_unit_projectiveIdeal_of_relativeIdeal k r hr i D.subschemeι b e principal hv,
    surjective_pullbackGlobalSections_of_relativeIdeal k r hr i D.subschemeι b e principal hv⟩

/-- For a proper Cohen–Macaulay surface cut out by a nonzero homogeneous form
of degree `d`, choose a single positive degree bound for the vanishing of the
negative Cartier class and restriction of degree-`d` equations to the curve. -/
theorem exists_curve_firstStage_restriction_of_form
    (k : Type u) [Field k] (d : ℕ) (q : polyGrading k 3 d)
    (hq : (q : MvPolynomial (Fin 4) k) ≠ 0)
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k 3)).Modules] :
    let S := (formZeroScheme k 3 d q).subscheme
    let i := (formZeroScheme k 3 d q).subschemeι
    ∀ [HasExt.{u} S.Modules] (_ : IsCohenMacaulay S) (_ : TopologicalSpace.Equidimensional S)
      (_ : topologicalKrullDim S = 2)
      (M : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property M],
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (D : S.IdealSheafData) [IsEffectiveCartierDivisor D],
        (invertibleSheaf D ≅ idealTensor M (curveTwist i (n : ℤ))) →
        Subsingleton (Ext.{u} S.unitModule (negativeTwist D : S.Modules) 1) ∧
        Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading k 3)).unitModule
          (idealTensor (immersionIdeal (D.subschemeι ≫ i)) (twistingSheaf (polyGrading k 3) (d : ℤ))) 1) ∧
        Function.Surjective (pullbackGlobalSections (D.subschemeι ≫ i)
          (twistingSheaf (polyGrading k 3) (d : ℤ))) := by
  intro S i hS hCM hequi hdim M hM
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (formZeroScheme k 3 d q).subschemeι)
  let p := i ≫ projModelToSpec k 3
  have : IsProper p := inferInstanceAs (IsProper (i ≫ projModelToSpec k 3))
  obtain ⟨b, hb⟩ := exists_subsingleton_ext_unit_curveIdeal_twist p i hCM hequi hdim M 0
  obtain ⟨c, hc⟩ := exists_curve_firstStage_restriction k 3 (by decide) p hCM hequi hdim i M
    (-(d : ℤ)) (d : ℤ) (immersionIdealIsoOfForm k 3 d q hq)
  refine ⟨max b.toNat c.toNat, ?_⟩
  intro n hn D hD hpos
  have hn₁ : b ≤ (n : ℤ) := by have := (le_max_left b.toNat c.toNat).trans hn; omega
  have hn₂ : c ≤ (n : ℤ) := by have := (le_max_right b.toNat c.toNat).trans hn; omega
  let N : S.Modules := negativeTwist D
  let e : idealTensor N (curveTwist i 0) ≅ N := whiskerLeftIso N (curveTwistZeroIso i) ≪≫ ρ_ N
  exact ⟨subsingleton_ext_of_iso_target S.unitModule e 1 (hb n hn₁ D hpos), hc n hn₂ D hpos⟩

end HartshorneC
