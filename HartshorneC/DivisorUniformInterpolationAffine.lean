module

public import HartshorneC.DivisorCurveRestriction
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.AdicInverseSystem.Sections

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.AffineBaseChange (isQuasicoherent_pullback)

namespace HartshorneC

universe u

/-- On an affine scheme a quasi-coherent quotient of a restricted module
inherits surjectivity of restriction from the original module. -/
theorem surjective_restriction_of_epi_pullback_of_isAffine
    {X S Z : Scheme.{u}} [IsAffine Z] (i : S ⟶ X) (j : Z ⟶ S)
    (F : X.Modules) (G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]
    (q : (Scheme.Modules.pullback i).obj F ⟶ G) [Epi q]
    (h : Function.Surjective (pullbackGlobalSections (j ≫ i) F)) :
    Function.Surjective (pullbackGlobalSections j G) := by
  let Fi := (Scheme.Modules.pullback i).obj F
  let : Fi.IsQuasicoherent := isQuasicoherent_pullback i F
  let Fj := (Scheme.Modules.pullback j).obj Fi
  let Gj := (Scheme.Modules.pullback j).obj G
  let : Fj.IsQuasicoherent := isQuasicoherent_pullback j Fi
  let : Gj.IsQuasicoherent := isQuasicoherent_pullback j G
  let qj : Fj ⟶ Gj := (Scheme.Modules.pullback j).map q
  have : Epi qj := inferInstanceAs (Epi ((Scheme.Modules.pullback j).map q))
  let e := (Scheme.Modules.pullbackComp j i).symm.app F
  have he : Function.Injective (e.inv.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).1
  intro t
  obtain ⟨z, hz⟩ := Stacks.Algebraization.surjective_app_of_epi_of_isAffineOpen qj
    ⟨⊤, isAffineOpen_top Z⟩ t
  obtain ⟨s, hs⟩ := h (e.inv.app ⊤ z)
  have hcomp : pullbackGlobalSections j Fi (pullbackGlobalSections i F s) = z := by
    apply he
    exact (SectionsEqualizer.pullbackGlobalSections_comp j i F s).trans hs
  refine ⟨q.app ⊤ (pullbackGlobalSections i F s), ?_⟩
  exact (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality j q _).trans
    ((congrArg (fun x => qj.app ⊤ x) hcomp).trans hz)

/-- A quotient of an ambient module onto the pushforward along a closed
immersion is, by adjunction, a quotient of the restricted ambient module. -/
theorem epi_closedImmersion_adjoint_hom {X S : Scheme.{u}} (i : S ⟶ X) [IsClosedImmersion i]
    {F : X.Modules} {G : S.Modules} (q : F ⟶ (Scheme.Modules.pushforward i).obj G) [Epi q] :
    Epi (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv F G).symm q) := by
  let l := Scheme.Modules.pullback i
  let r := Scheme.Modules.pushforward i
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let : r.Full := Stacks.ClosedImmersion.full_pushforward i
  let : r.Faithful := Stacks.ClosedImmersion.faithful_pushforward i
  rw [Adjunction.homEquiv_counit]
  exact epi_comp (l.map q) (adj.counit.app G)

end HartshorneC
