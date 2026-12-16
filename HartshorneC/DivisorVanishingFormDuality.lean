module

public import HartshorneC.DivisorVanishingForms
public import HartshorneC.DivisorVanishingIdealTransport
public import HartshorneC.DivisorVanishingTensorDual

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf)

namespace HartshorneC

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In large degree, first cohomology vanishing of the positive Cartier twist
follows from a Serre duality bijection with the degree-minus-four twist of the
hypersurface. -/
theorem exists_subsingleton_ext_unit_invertibleSheaf_form_of_duality
    (k : Type u) [Field k] (n : ℕ) (hn : 2 < n) {Y : Scheme.{u}}
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k n)).Modules]
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion f] :
    ∃ d₀ : ℕ, ∀ (d : ℕ) (_ : d₀ ≤ d) (q : polyGrading k n d)
      (_ : (q : MvPolynomial (Fin (n + 1)) k) ≠ 0),
      let S := (formZeroScheme k n d q).subscheme
      let i := (formZeroScheme k n d q).subschemeι
      let p := i ≫ projToSpecCoeff k n
      let W := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) ((d : ℤ) - 4))
      ∀ [HasExt.{u} S.Modules] [HasDerivedCategory.{v} S.Modules] (j : Y ⟶ S)
        [IsClosedImmersion j] (_ : j ≫ i = f) [IsEffectiveCartierDivisor j.ker]
        (_ : zExt (C := S.Modules) (invertibleSheaf j.ker) W 1 ≃
          (cohomologyOverField k p (invertibleSheaf j.ker) 1 →ₗ[k] k)),
        Subsingleton (Ext.{u} S.unitModule (invertibleSheaf j.ker) 1) := by
  obtain ⟨d₀, hd₀⟩ := exists_subsingleton_ext_unit_relativeIdeal_form k n hn f
  refine ⟨d₀, ?_⟩
  intro d hd q hq S i p W hS hderived j hj hji hD dual
  let D := j.ker
  have hvan : Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal j) W) 1) :=
    hd₀ d hd q hq j hji
  have eI : immersionIdeal j ≅ immersionIdeal D.subschemeι :=
    immersionIdealIsoOfKernelEq j D.subschemeι D.ker_subschemeι.symm
  let T : S.Modules ⥤ S.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor S.sheaf).flip.obj W
  have hvanD : Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal D.subschemeι) W) 1) :=
    subsingleton_ext_of_iso_target S.unitModule (T.mapIso eI) 1 hvan
  exact subsingleton_ext_unit_invertibleSheaf_of_ideal_duality p W D dual hvanD

end HartshorneC
