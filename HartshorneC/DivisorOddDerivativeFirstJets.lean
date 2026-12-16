module

public import HartshorneC.DivisorOddDerivativeFixedSections
public import HartshorneC.IncidenceOddProjectionDerivative

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.Bertini Stacks.VeryAmpleFixedTwist

namespace HartshorneC

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

/-- The complete linear system of an immersive line bundle generates the
bundle and separates first jets at each closed point. -/
theorem completeSectionFamily_generates_and_surjective_evalVector
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [IsInvertibleModule X L] [L.IsCoherent] (hL : FamilyImmersion f L) :
    let D := completeSectionFamily f L
    D.Generates ∧ ∀ x : X, IsClosed ({x} : Set X) → Function.Surjective (D.evalVector x) := by
  let D := completeSectionFamily f L
  have hL' := hL
  obtain ⟨m, s, hgen, _⟩ := hL'
  constructor
  · apply Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem
    intro x
    obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks s hgen x
    exact ⟨s i, hi⟩
  · obtain ⟨m', s', hjet⟩ := exists_surjective_evalCoord_of_familyImmersion f L hL
    intro x hx
    exact surjective_evalVector_of_sections D s' (hjet x hx)

/-- Restricting a generating first-jet system to a closed subscheme preserves
generation and first-jet separation. -/
theorem restrictDerivativeFamily_generates_and_surjective_evalVector
    (D : FamilyDivisors.{0, 0}) {Y : Scheme} (i : Y ⟶ D.X) [IsClosedImmersion i]
    (hgen : D.Generates)
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → Function.Surjective (D.evalVector x)) :
    let E := restrictDerivativeFamily D i
    E.Generates ∧ ∀ y : Y, IsClosed ({y} : Set Y) → Function.Surjective (E.evalVector y) := by
  let E := restrictDerivativeFamily D i
  constructor
  · exact AlgebraicGeometry.generatesStalks_pullbackGlobalSections i D.L D.sectionOf hgen
  · intro y hy
    refine surjective_evalVector_restrictDerivativeFamily D i y (hjet (i y) ?_)
    simpa only [Set.image_singleton] using i.isClosedEmbedding.isClosedMap {y} hy

/-- Complete systems of sufficiently high ample powers generate and separate
first jets everywhere, as do their restrictions to any closed subscheme. -/
theorem exists_eventually_completeSectionFamily_generates_and_surjective_evalVector
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f]
    (H : X.Modules) [IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      let D := completeSectionFamily f (tensorPowModule X H n)
      (D.Generates ∧ ∀ x : X, IsClosed ({x} : Set X) → Function.Surjective (D.evalVector x)) ∧
      ∀ {Y : Scheme} (i : Y ⟶ D.X) [IsClosedImmersion i],
        let E := restrictDerivativeFamily D i
        E.Generates ∧ ∀ y : Y, IsClosed ({y} : Set Y) → Function.Surjective (E.evalVector y) := by
  let hA := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨N, -, hN⟩ := exists_eventually_familyImmersion_tensorPowModule f H hA inferInstance
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hgen, hjet⟩ := completeSectionFamily_generates_and_surjective_evalVector
    f (tensorPowModule X H n) (hN n hn)
  exact ⟨⟨hgen, hjet⟩, fun i _ =>
    restrictDerivativeFamily_generates_and_surjective_evalVector _ i hgen hjet⟩

#print axioms exists_eventually_completeSectionFamily_generates_and_surjective_evalVector

end HartshorneC
