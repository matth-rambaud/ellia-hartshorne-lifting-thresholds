module

public import HartshorneC.DivisorOddDerivativeRankUnramified
public import HartshorneC.IncidenceOddProjectionPointJets

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Stacks.Ample Stacks.Bertini Stacks.ImmersionEvaluationSurjective Stacks.InvertibleStalk
open Stacks.SectionsVanishingOnSubscheme
open Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The point-vanishing family still separates cotangent vectors at the
vanishing point whenever the complete family separates first jets there. -/
theorem pointVanishingProjectionFamily_cotangent_at_point
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 2 f] {L : X.Modules} [IsInvertibleModule X L] [L.IsCoherent]
    {x : X} {t : Γ(L, ⊤)} (hx : IsClosed ({x} : Set X)) (ht : x ∈ nonvanishingLocus L t)
    (hjet : Function.Surjective ((completeSectionFamily f L).evalVector x)) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    Function.Surjective ((sectionCotangentCoordinates f hx ht).comp
      (pointVanishingProjectionFamily f L x).ψ) := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  apply surjective_sectionCotangentCoordinates_comp
  intro a
  obtain ⟨s, hs, hsa⟩ := exists_stalkCoord_approx_sq_vanishing f x hjet t ht a
  exact ⟨⟨s, (mem_sectionVanishingSubmodule (completeSectionFamily f L) x s).mpr hs⟩, hsa⟩

/-- At every other closed point, second-jet separation of the vanishing
family supplies surjectivity on cotangent vectors. -/
theorem pointVanishingProjectionFamily_cotangent_off_point
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 2 f] {L : X.Modules} [IsInvertibleModule X L] [L.IsCoherent]
    (x₀ : X) {x : X} {t : Γ(L, ⊤)} (hx : IsClosed ({x} : Set X)) (ht : x ∈ nonvanishingLocus L t)
    (hjet : ∀ a : X.presheaf.stalk x, ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
      stalkCoord L ht s - a ∈ maximalIdeal (X.presheaf.stalk x) ^ 3) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    Function.Surjective ((sectionCotangentCoordinates f hx ht).comp
      (pointVanishingProjectionFamily f L x₀).ψ) := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  apply surjective_sectionCotangentCoordinates_comp
  intro a
  obtain ⟨s, hs, hsa⟩ := hjet (a : X.presheaf.stalk x)
  exact ⟨⟨s, (mem_sectionVanishingSubmodule (completeSectionFamily f L) x₀ s).mpr hs⟩,
    Ideal.pow_le_pow_right (by decide : 2 ≤ 3) hsa⟩

/-- Successive linear conditions give rank two at every exceptional point.
At the special point the first of the new sections supplements the fixed
nonzero differential. -/
theorem exists_rankTwo_avoidance_constraints_with_fixed
    {k K₀ V : Type} [Field k] [Field K₀] [Algebra k K₀]
    [AddCommGroup V] [Module k V] {ι : Type}
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
    (e₀ : V →ₗ[k] (Fin 2 → K₀)) (he₀ : Function.Surjective e₀)
    (b : Fin 2 → K₀) (hb : b ≠ 0)
    (e : ∀ i, V →ₗ[k] (Fin 2 → K i)) (he : ∀ i, Function.Surjective (e i)) :
    ∃ ℓ : Unit ⊕ ι → V →ₗ[k] k, (∀ i, ℓ i ≠ 0) ∧ ∀ v : V, (∀ i, ℓ i v ≠ 0) →
      ∃ m : ι → V →ₗ[k] k, (∀ i, m i ≠ 0) ∧ ∀ w : V, (∀ i, m i w ≠ 0) →
        (b 0 * e₀ v 1 - b 1 * e₀ v 0 ≠ 0) ∧
        ∀ i, e i v 0 * e i w 1 - e i v 1 * e i w 0 ≠ 0 := by
  obtain ⟨ℓ₀, hℓ₀, hfix⟩ := exists_rankTwo_avoidance_constraint_fixed e₀ he₀ b hb
  obtain ⟨ℓ, hℓ, hpts⟩ := exists_rankTwo_avoidance_constraints K e he
  refine ⟨Sum.elim (fun _ => ℓ₀) ℓ, Sum.rec (fun _ => hℓ₀) hℓ, fun v hv => ?_⟩
  obtain ⟨m, hm, hmv⟩ := hpts v (fun j => hv (.inr j))
  exact ⟨m, hm, fun w hw => ⟨hfix v (hv (.inl ())), hmv w hw⟩⟩

/-- The two successive choices of sections can enforce unramifiedness at
all exceptional points and at the designated point. -/
theorem exists_pointVanishingProjectionFamily_unramified_constraints
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 2 f] {L : X.Modules} [IsInvertibleModule X L] [L.IsCoherent]
    (hL : Scheme.Modules.IsAmple X L) (s₀ s₁ : Γ(L, ⊤)) (x₀ : X)
    (hx₀ : IsClosed ({x₀} : Set X)) (ht₀ : x₀ ∈ nonvanishingLocus L s₀)
    (hjet₀ : Function.Surjective ((completeSectionFamily f L).evalVector x₀))
    (hfixed :
      letI : Algebra k (X.presheaf.stalk x₀) := (baseGerm f x₀).toAlgebra
      sectionCotangentCoordinates f hx₀ ht₀ s₁ ≠ 0)
    {ι : Type} (z : ι → X) (hz : ∀ i, IsClosed ({z i} : Set X))
    (ht : ∀ i, z i ∈ nonvanishingLocus L s₀)
    (hjet : ∀ i (a : X.presheaf.stalk (z i)), ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
      stalkCoord L (ht i) s - a ∈ maximalIdeal (X.presheaf.stalk (z i)) ^ 3) :
    let D := pointVanishingProjectionFamily f L x₀
    ∃ ℓ : Unit ⊕ ι → D.V →ₗ[k] k, (∀ i, ℓ i ≠ 0) ∧ ∀ v : D.V, (∀ i, ℓ i v ≠ 0) →
      ∃ m : ι → D.V →ₗ[k] k, (∀ i, m i ≠ 0) ∧ ∀ w : D.V, (∀ i, m i w ≠ 0) →
        let s : Fin 4 → Γ(L, ⊤) := ![s₀, s₁, D.sectionOf v, D.sectionOf w]
        ∀ hs : GeneratesStalks s,
          UnramifiedAt (projectionOfSections f s hs) x₀ ∧
            ∀ i, UnramifiedAt (projectionOfSections f s hs) (z i) := by
  let D := pointVanishingProjectionFamily f L x₀
  let : Algebra k (X.presheaf.stalk x₀) := (baseGerm f x₀).toAlgebra
  let : ∀ i, Algebra k (X.presheaf.stalk (z i)) := fun i => (baseGerm f (z i)).toAlgebra
  let K (i : ι) := ResidueField (X.presheaf.stalk (z i))
  let : ∀ i, Field (K i) := fun _ => inferInstanceAs (Field (ResidueField _))
  let : ∀ i, Algebra k (K i) := fun _ => inferInstanceAs (Algebra k (ResidueField _))
  let e (i : ι) : D.V →ₗ[k] (Fin 2 → K i) :=
    (sectionCotangentCoordinates f (hz i) (ht i)).comp D.ψ
  let e₀ := (sectionCotangentCoordinates f hx₀ ht₀).comp D.ψ
  let b := sectionCotangentCoordinates f hx₀ ht₀ s₁
  obtain ⟨ℓ, hℓ, hh⟩ := exists_rankTwo_avoidance_constraints_with_fixed K
    e₀ (pointVanishingProjectionFamily_cotangent_at_point f hx₀ ht₀ hjet₀) b hfixed e
    (fun i => pointVanishingProjectionFamily_cotangent_off_point f x₀ (hz i) (ht i) (hjet i))
  refine ⟨ℓ, hℓ, fun v hv => ?_⟩
  obtain ⟨m, hm, hmore⟩ := hh v hv
  refine ⟨m, hm, fun w hw hs => ?_⟩
  let s : Fin 4 → Γ(L, ⊤) := ![s₀, s₁, D.sectionOf v, D.sectionOf w]
  let : IsFinite (projectionOfSections f s hs) := isFinite_projectionOfSections f hL s hs
  obtain ⟨hd₀, hd⟩ := hmore w hw
  exact ⟨unramifiedAt_projectionOfSections_of_sectionCotangent_det
      f s hs x₀ hx₀ 0 ht₀ ⟨1, by decide⟩ ⟨2, by decide⟩ hd₀,
    fun i => unramifiedAt_projectionOfSections_of_sectionCotangent_det
      f s hs (z i) (hz i) 0 (ht i) ⟨2, by decide⟩ ⟨3, by decide⟩ (hd i)⟩

#print axioms exists_pointVanishingProjectionFamily_unramified_constraints
#print axioms exists_rankTwo_avoidance_constraints_with_fixed
#print axioms pointVanishingProjectionFamily_cotangent_at_point
#print axioms pointVanishingProjectionFamily_cotangent_off_point

end HartshorneC
