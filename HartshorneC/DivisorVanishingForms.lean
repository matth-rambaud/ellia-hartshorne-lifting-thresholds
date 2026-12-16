module

public import HartshorneC.DivisorVanishingHypersurface
public import HartshorneC.DivisorVanishingSurface

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.ProjectiveCohomology (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In every sufficiently high degree, a nonzero homogeneous form cutting out a
hypersurface that contains a fixed subscheme gives the vanishing of the first
cohomology of the relative ideal twisted by the degree minus four. -/
theorem exists_subsingleton_ext_unit_relativeIdeal_form
    (k : Type u) [Field k] (n : ℕ) (hn : 2 < n) {Y : Scheme.{u}}
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k n)).Modules]
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion f] :
    ∃ d₀ : ℕ, ∀ (d : ℕ) (_ : d₀ ≤ d) (q : polyGrading k n d)
      (_ : (q : MvPolynomial (Fin (n + 1)) k) ≠ 0),
      let S := (formZeroScheme k n d q).subscheme
      let i := (formZeroScheme k n d q).subschemeι
      ∀ [HasExt.{u} S.Modules] (j : Y ⟶ S) (_ : j ≫ i = f),
        Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal j)
          ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) ((d : ℤ) - 4)))) 1) := by
  obtain ⟨e₀, he₀⟩ := exists_subsingleton_ext_unit_relativeIdeal_twist k n hn f
  refine ⟨(e₀ + 4).toNat, ?_⟩
  intro d hd q hq S i hS j hj
  have he : e₀ ≤ (d : ℤ) - 4 := by omega
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (formZeroScheme k n d q).subschemeι)
  exact he₀ ((d : ℤ) - 4) he i j hj (-(d : ℤ)) (immersionIdealIsoOfForm k n d q hq)

end HartshorneC
