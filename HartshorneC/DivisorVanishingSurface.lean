module

public import HartshorneC.DivisorVanishingIdealTwist
public import HartshorneC.DivisorVanishingProjective
public import StacksFrontier.AlgebraicGeometry.ProjNoetherian.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.ProjectiveCohomology (polyGrading)
open Stacks.AlgebraicGeometry.ProjTwistFunctor (twistFunctor)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistSheafOfModules twistingSheaf)
open Stacks.ProjectiveSpace.SerreVanishing

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In large twists, the ambient ideal of a fixed closed subscheme of projective
space has zero first cohomology. The threshold is chosen before choosing any
hypersurface containing the subscheme. -/
theorem exists_subsingleton_ext_unit_immersionIdeal_twist
    (k : Type u) [Field k] (n : ℕ) {Y : Scheme.{u}}
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k n)).Modules]
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion f] :
    ∃ e₀ : ℤ, ∀ e : ℤ, e₀ ≤ e →
      Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading k n)).unitModule
        (twistSheafOfModules (polyGrading k n) (immersionIdeal f) e) 1) := by
  have : IsNoetherian (AlgebraicGeometry.Proj (polyGrading k n)) :=
    Stacks.AlgebraicGeometry.Proj.isNoetherian_proj (polyGrading k n)
  exact exists_subsingleton_ext_unit_projective_coherent_twist k n _
    (immersionIdeal_isCoherent f) 1 (by decide)

/-- For a closed subscheme of a hypersurface, the corresponding relative ideal
twist has vanishing first cohomology if the ambient ideal twist does. The
hypersurface ideal is specified by its identification with a twisting sheaf. -/
theorem subsingleton_ext_unit_relativeIdeal_twist
    (k : Type u) [Field k] (n : ℕ) (hn : 2 < n) {Y S : Scheme.{u}}
    [HasExt.{u} S.Modules] [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k n)).Modules]
    (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
    (j : Y ⟶ S) (b e : ℤ) (principal : immersionIdeal i ≅ twistingSheaf (polyGrading k n) b)
    (hmiddle : Subsingleton (Ext.{u} (AlgebraicGeometry.Proj (polyGrading k n)).unitModule
      (twistSheafOfModules (polyGrading k n) (immersionIdeal (j ≫ i)) e) 1)) :
    Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal j)
      ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) e))) 1) := by
  let 𝒜 := polyGrading k n
  let P := AlgebraicGeometry.Proj 𝒜
  let L : P.Modules := P.unitModule
  let T : P.Modules ⥤ P.Modules := twistFunctor 𝒜 e
  have hleftIso : T.obj (immersionIdeal i) ≅ twistingSheaf 𝒜 (b + e) :=
    T.mapIso principal ≪≫ twistOfTwistingSheafIso 𝒜 (adjoin_one_polyGrading k n) b e
  have hv : Subsingleton (Ext.{u} L (twistingSheaf 𝒜 (b + e)) 2) :=
    subsingleton_ext_unit_projective_twistingSheaf k n (b + e) 2 (by decide) hn
  have hleft : Subsingleton (Ext.{u} L (T.obj (immersionIdeal i)) 2) :=
    subsingleton_ext_of_iso_target L hleftIso.symm 2 hv
  exact subsingleton_ext_unit_of_twisted_ideal_sequence 𝒜 j i
    (adjoin_range_one_polyGrading k n) e hleft hmiddle

/-- A fixed closed subscheme has a uniform cohomology bound in every containing
hypersurface whose ideal is identified with a twisting sheaf. On projective
three-space one can take the twist parameter to be the hypersurface degree
minus four. -/
theorem exists_subsingleton_ext_unit_relativeIdeal_twist
    (k : Type u) [Field k] (n : ℕ) (hn : 2 < n) {Y : Scheme.{u}}
    [HasExt.{u} (AlgebraicGeometry.Proj (polyGrading k n)).Modules]
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion f] :
    ∃ e₀ : ℤ, ∀ e : ℤ, e₀ ≤ e →
      ∀ {S : Scheme.{u}} [HasExt.{u} S.Modules]
        (i : S ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
        (j : Y ⟶ S) (_ : j ≫ i = f) (b : ℤ)
        (_ : immersionIdeal i ≅ twistingSheaf (polyGrading k n) b),
      Subsingleton (Ext.{u} S.unitModule (idealTensor (immersionIdeal j)
        ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) e))) 1) := by
  obtain ⟨e₀, he₀⟩ := exists_subsingleton_ext_unit_immersionIdeal_twist k n f
  refine ⟨e₀, ?_⟩
  intro e he S hS i hi j hji b eprincipal
  apply subsingleton_ext_unit_relativeIdeal_twist k n hn i j b e eprincipal
  rw [hji]
  exact he₀ e he

end HartshorneC
