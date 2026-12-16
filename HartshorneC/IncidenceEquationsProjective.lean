module

public import HartshorneC.IncidenceEquationsPolynomial
public import HartshorneC.PinchLineLift
public import HartshorneC.PinchLinePoint

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A flat embedded lift of a line supplies two equations in its ideal
and the kernel frame determined by those equations. -/
theorem LineFrame.UnitMinor.exists_lifted_line_equations
    {R k : Type} [CommRing R] [IsDomain R] [Field k]
    {L : LineFrame k} (P : L.UnitMinor)
    (π : R) (hπ : π ≠ 0) (n : ℕ) (hn : 0 < n)
    (red : Trunc π n →+* k) [IsLocalHom red] (hred : Function.Surjective red)
    (hker : RingHom.ker red = Ideal.span {truncMap π n π})
    {X : Scheme} (i : X ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion i]
    [Flat (i ≫ projModelToSpec (Trunc π n) 3)]
    (u : polynomialP1 (.of k) ⟶ X) (hcart : IsPullback u P.embedding i (modRed red)) :
    ∃ E : LiftedLineEquations red L,
      (E.first : Poly (Trunc π n)) ∈ idealOfClosedSubscheme (grading (Trunc π n)) i ∧
      (E.second : Poly (Trunc π n)) ∈ idealOfClosedSubscheme (grading (Trunc π n)) i := by
  obtain ⟨ℓ, m, q₁, q₂, hℓi, hℓj, hmi, hmj, hℓm, h₁, h₂, hq₁, hq₂⟩ :=
    P.exists_lifted_equations π hπ n hn red hred hker i u hcart
  exact ⟨P.equationsOfReductions red hℓi hℓj hmi hmj hℓm q₁ q₂ hq₁ hq₂, h₁, h₂⟩

/-- A common point of the two subschemes over a local algebra supplies a
primitive crossing of the frames recovered from their equations. -/
theorem LineFormPair.mapped_crosses_of_localPoint
    {R S : Type} [CommRing R] [CommRing S] [IsLocalRing S]
    (E E' : LineFormPair R)
    (f : R →+* S) (g : Spec (.of S) ⟶ polynomialP3 (.of R))
    (hg : g ≫ projModelToSpec R 3 = Spec.map (CommRingCat.ofHom f))
    {X Y : Scheme} (i : X ⟶ polynomialP3 (.of R)) (i' : Y ⟶ polynomialP3 (.of R))
    [IsClosedImmersion i] [IsClosedImmersion i']
    (u : Spec (.of S) ⟶ X) (u' : Spec (.of S) ⟶ Y)
    (hu : u ≫ i = g) (hu' : u' ≫ i' = g)
    (h₁ : (E.first : Poly R) ∈ idealOfClosedSubscheme (grading R) i)
    (h₂ : (E.second : Poly R) ∈ idealOfClosedSubscheme (grading R) i)
    (h₁' : (E'.first : Poly R) ∈ idealOfClosedSubscheme (grading R) i')
    (h₂' : (E'.second : Poly R) ∈ idealOfClosedSubscheme (grading R) i') :
    (E.frame.map f).crosses (E'.frame.map f) := by
  obtain ⟨j, v, hv, hvan⟩ := exists_normalized_coords_of_localPoint f g hg
  exact E.mapped_crosses_of_common_zero E' f v ⟨j, hv.symm ▸ isUnit_one⟩
    ⟨hvan i u hu E.first h₁, hvan i u hu E.second h₂⟩
    ⟨hvan i' u' hu' E'.first h₁', hvan i' u' hu' E'.second h₂'⟩

end HartshorneC
