module

public import HartshorneC.IncidenceOddSerre
public import HartshorneC.DivisorCurveIdealRestriction
public import HartshorneC.IncidenceGraphTwistCancel
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
public import StacksFrontier.AlgebraicGeometry.Meromorphic.RegularSectionExistence
public import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.ClosedPoints

/-!
# Interpolation on a closed subscheme and existence of regular sections
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule)

namespace HartshorneC

universe u

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

/-- All sufficiently high positive multiples of an ample twist allow
interpolation on a fixed closed subscheme. -/
theorem exists_surjective_pullbackGlobalSections_twist
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X B : Scheme.{u}} [HasExt.{u} X.Modules]
    (f : X ⟶ Spec (.of R)) [IsProper f] (b : B ⟶ X) [IsClosedImmersion b]
    (A H : X.Modules) [Stacks.Ample.IsInvertibleModule X A] [Stacks.Ample.IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Function.Surjective (pullbackGlobalSections b (twistModule X H A ((p * n : ℕ) : ℤ))) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsCoherent (immersionIdeal b) := immersionIdeal_isCoherent b
  obtain ⟨N, hN⟩ := exists_subsingleton_ext_unit_idealTensor_twist f (immersionIdeal b) A H hH p hp
  refine ⟨N, fun n hn => ?_⟩
  have : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (twistModule X H A ((p * n : ℕ) : ℤ)) :=
    IncidenceGraphTwist.isInvertible_twistModule H A _
  exact surjective_pullbackGlobalSections_of_ext_one_idealTensor b _ (hN n hn)

/-- On an integral scheme a section with a prescribed nonzero pullback
is regular. -/
theorem exists_regular_section_extending
    {X B : Scheme.{u}} [IsIntegral X] (b : B ⟶ X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (hsurj : Function.Surjective (pullbackGlobalSections b L))
    (t : Γ((Scheme.Modules.pullback b).obj L, ⊤)) (ht : t ≠ 0) :
    ∃ s : Γ(L, ⊤), pullbackGlobalSections b L s = t ∧
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property (Stacks.Divisors.sectionsOfTop L s) := by
  obtain ⟨s, hs⟩ := hsurj t
  have hne : s ≠ 0 := by
    intro hz
    apply ht
    rw [← hs, hz, pullbackGlobalSections_eq_unit]
    exact (((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app L).app ⊤).hom.map_zero
  refine ⟨s, hs, isRegularSection_of_eval_top_ne_zero L _ ?_⟩
  rwa [Stacks.Divisors.sectionsOfTop_eval_top]

/-- Every sufficiently high twist on a proper integral scheme over a
Noetherian affine base has a regular section. The section may be chosen
to have nonzero value at one fixed closed point. -/
theorem exists_eventually_regular_section_twist
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsIntegral X] [HasExt.{u} X.Modules]
    (f : X ⟶ Spec (.of R)) [IsProper f]
    (A H : X.Modules) [Stacks.Ample.IsInvertibleModule X A] [Stacks.Ample.IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((p * n : ℕ) : ℤ)
      ∃ s : Γ(L, ⊤), pullbackGlobalSections (X.fromSpecResidueField x) L s ≠ 0 ∧
        IsRegularSection X.sheaf.obj X.ringCatSheaf.property (Stacks.Divisors.sectionsOfTop L s) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨x, _, hx⟩ := Stacks.SerreAffinenessCriterion.exists_isClosed_singleton_mem
    (isClosed_univ : IsClosed (Set.univ : Set X)) Set.univ_nonempty
  let b := X.fromSpecResidueField x
  have : IsClosedImmersion b := isClosed_singleton_iff_isClosedImmersion.mp hx
  obtain ⟨N, hN⟩ := exists_surjective_pullbackGlobalSections_twist f b A H hH p hp
  refine ⟨x, hx, N, fun n hn => ?_⟩
  let L := twistModule X H A ((p * n : ℕ) : ℤ)
  have : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L :=
    IncidenceGraphTwist.isInvertible_twistModule H A _
  let M := (Scheme.Modules.pullback b).obj L
  let Z := Spec (X.residueField x)
  obtain ⟨e⟩ := nonempty_iso_unit_of_isInvertible_spec_isLocalRing (X.residueField x) M
  let t : Γ(M, ⊤) := e.inv.app ⊤ (1 : Γ(Z, ⊤))
  have ht : t ≠ 0 := by
    intro hz
    apply one_ne_zero (α := Γ(Z, ⊤))
    exact (AddCommGrpCat.mono_iff_injective (e.inv.app ⊤)).1 inferInstance
      (hz.trans ((e.inv.app ⊤).hom.map_zero).symm)
  obtain ⟨s, hs, hreg⟩ := exists_regular_section_extending b L (hN n hn) t ht
  exact ⟨s, fun hz => ht (hs.symm.trans hz), hreg⟩

#print axioms exists_surjective_pullbackGlobalSections_twist
#print axioms exists_regular_section_extending
#print axioms exists_eventually_regular_section_twist

end HartshorneC
