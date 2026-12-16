module

public import HartshorneC.OddSplitReduction
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic

/-!
# Conormal reduction on the closed subscheme

A closed immersion has fully faithful module pushforward. Thus the
section of conormal reduction can be supplied on the closed subscheme.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section IntrinsicConormal

variable {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (D : X₀.IdealSheafData)

/-- The special conormal is the pushforward of its conormal on the closed
subscheme along its immersion into the lifted ambient scheme. -/
def specialConormalPushforwardIso : specialConormal r D ≅
    (Scheme.Modules.pushforward (D.subschemeι ≫ r)).obj (closedConormal D.subschemeι) :=
  (Scheme.Modules.pushforwardComp D.subschemeι r).app _

/-- Conormal reduction as a morphism of modules on the closed subscheme. -/
def intrinsicConormalReduction : closedConormal (D.subschemeι ≫ r) ⟶ closedConormal D.subschemeι :=
  (Stacks.ClosedImmersion.fullyFaithfulPushforward (D.subschemeι ≫ r)).preimage
    (conormalReduction r D ≫ (specialConormalPushforwardIso r D).hom)

theorem pushforward_intrinsicConormalReduction :
    (Scheme.Modules.pushforward (D.subschemeι ≫ r)).map (intrinsicConormalReduction r D) =
      conormalReduction r D ≫ (specialConormalPushforwardIso r D).hom :=
  (Stacks.ClosedImmersion.fullyFaithfulPushforward (D.subschemeι ≫ r)).map_preimage _

/-- Conormal reduction splits on the closed subscheme precisely when it
splits on the lifted ambient scheme. -/
theorem conormalReduction_splits_iff :
    (∃ σ : specialConormal r D ⟶ ambientConormal (D.subschemeι ≫ r),
      σ ≫ conormalReduction r D = 𝟙 _) ↔
    (∃ σ : closedConormal D.subschemeι ⟶ closedConormal (D.subschemeι ≫ r),
      σ ≫ intrinsicConormalReduction r D = 𝟙 _) := by
  let k := D.subschemeι ≫ r
  let F := Scheme.Modules.pushforward k
  let ff := Stacks.ClosedImmersion.fullyFaithfulPushforward k
  let e := specialConormalPushforwardIso r D
  let ρ := conormalReduction r D
  let ρ' := intrinsicConormalReduction r D
  have hρ : F.map ρ' = ρ ≫ e.hom := pushforward_intrinsicConormalReduction r D
  constructor
  · rintro ⟨σ, hσ⟩
    let s := ff.preimage (e.inv ≫ σ)
    have hs : F.map s = e.inv ≫ σ := ff.map_preimage _
    refine ⟨s, ff.map_injective ?_⟩
    rw [Functor.map_comp, F.map_id, hs, hρ, Category.assoc, ← Category.assoc σ,
      hσ, Category.id_comp, Iso.inv_hom_id]
  · rintro ⟨s, hs⟩
    refine ⟨e.hom ≫ F.map s, (cancel_mono e.hom).mp ?_⟩
    rw [Category.assoc, Category.assoc, ← hρ, ← Functor.map_comp, hs, F.map_id,
      Category.comp_id, Category.id_comp]

end IntrinsicConormal

/-- The split-conormal Cartier lift with all conormal data supplied on
the divisor itself. -/
theorem exists_relativeCartier_lift_of_intrinsic_section {S X : Scheme.{u}} [Subsingleton S]
    (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (t : S) [IsClosedImmersion (f.fiberι t)] (D : (f.fiber t).IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (hsq : (f.fiberι t).ker ^ 2 = ⊥)
    (σ : closedConormal D.subschemeι ⟶ closedConormal (D.subschemeι ≫ f.fiberι t))
    (hs : σ ≫ intrinsicConormalReduction (f.fiberι t) D = 𝟙 _) :
    ∃ D' : X.IdealSheafData,
      D'.comap (f.fiberι t) = D ∧ IsRelativeEffectiveCartierDivisor f D' := by
  obtain ⟨σ', hs'⟩ := (conormalReduction_splits_iff (f.fiberι t) D).mpr ⟨σ, hs⟩
  exact exists_relativeCartier_lift_of_section f t D hD hsq σ' hs'

/-- A commutative square of conormal modules transports the section of
ambient reduction through the given section of the special comparison. -/
theorem exists_relativeCartier_lift_of_ambient_comparison {S X : Scheme.{u}} [Subsingleton S]
    (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (t : S) [IsClosedImmersion (f.fiberι t)] (D : (f.fiber t).IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (hsq : (f.fiberι t).ker ^ 2 = ⊥)
    {L L₀ : D.subscheme.Modules} (ρ : L ⟶ L₀)
    (a : L ⟶ closedConormal (D.subschemeι ≫ f.fiberι t))
    (a₀ : L₀ ⟶ closedConormal D.subschemeι)
    (hcomp : a ≫ intrinsicConormalReduction (f.fiberι t) D = ρ ≫ a₀)
    (s : L₀ ⟶ L) (hs : s ≫ ρ = 𝟙 L₀)
    (s₀ : closedConormal D.subschemeι ⟶ L₀) (hs₀ : s₀ ≫ a₀ = 𝟙 _) :
    ∃ D' : X.IdealSheafData,
      D'.comap (f.fiberι t) = D ∧ IsRelativeEffectiveCartierDivisor f D' := by
  refine exists_relativeCartier_lift_of_intrinsic_section f t D hD hsq (s₀ ≫ s ≫ a) ?_
  rw [Category.assoc, Category.assoc, hcomp, ← Category.assoc s, hs, Category.id_comp, hs₀]

#print axioms conormalReduction_splits_iff
#print axioms exists_relativeCartier_lift_of_intrinsic_section
#print axioms exists_relativeCartier_lift_of_ambient_comparison

end HartshorneC.OddSplit
