module

public import HartshorneC.LineObstruction
public import HartshorneC.IncidenceEquationsProjective

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

namespace LineFrame.UnitMinor

/-- The projective parametrization of a line is independent of the chosen pivot. -/
theorem embedding_eq {R : Type} [CommRing R] {L : LineFrame R} (P Q : L.UnitMinor) :
    P.embedding = Q.embedding := rfl

end LineFrame.UnitMinor

namespace Configuration

variable {p : ℕ} {k K : Type} [Field k] [Field K] {ι : ZMod p →+* k}

/-- Each left line in the configuration has a coordinate minor equal to one,
including after extending coefficients. -/
def leftUnitMinor (D : Configuration ι) (η : k →+* K) (i : Option (PrimePoint p)) :
    ((D.leftLine i).map η).UnitMinor := by
  cases i with
  | none =>
    refine ⟨0, 2, ?_⟩
    simp [leftLine, LineFrame.map, LineFrame.coordMinor, LineFrame.star]
  | some i =>
    refine ⟨1, 3, ?_⟩
    simp [leftLine, LineFrame.map, LineFrame.coordMinor, LineFrame.join]

/-- Each right line in the configuration has a coordinate minor equal to one,
including after extending coefficients. -/
def rightUnitMinor (D : Configuration ι) (η : k →+* K) (L : Bool ⊕ PrimeLine p) :
    ((D.rightLine L).map η).UnitMinor := by
  rcases L with b | L
  · cases b
    · refine ⟨0, 1, ?_⟩
      simp [rightLine, LineFrame.map, LineFrame.coordMinor, LineFrame.axisU]
    · refine ⟨2, 3, ?_⟩
      simp [rightLine, LineFrame.map, LineFrame.coordMinor, LineFrame.axisV]
  · refine ⟨0, 1, ?_⟩
    simp [rightLine, LineFrame.map, LineFrame.coordMinor, LineFrame.graph]

end Configuration

/-- A flat embedded lift of a line with its specified special-fibre parametrization. -/
structure ProjectiveLineLift {A K : Type} [CommRing A] [Field K]
    (red : A →+* K) (L : LineFrame K) where
  minor : L.UnitMinor
  scheme : Scheme
  inclusion : scheme ⟶ polynomialP3 (.of A)
  closedImmersion : IsClosedImmersion inclusion
  flat : Flat (inclusion ≫ projModelToSpec A 3)
  fibreInclusion : polynomialP1 (.of K) ⟶ scheme
  fibre : IsPullback fibreInclusion minor.embedding inclusion (modRed red)

attribute [instance] ProjectiveLineLift.closedImmersion ProjectiveLineLift.flat

namespace ProjectiveLineLift

/-- Two lifts have a common section over the coefficient spectrum when the
same projective section factors through both of their closed immersions. -/
def HasCommonSection {A K : Type} [CommRing A] [Field K] {red : A →+* K}
    {L M : LineFrame K} (P : ProjectiveLineLift red L) (Q : ProjectiveLineLift red M) : Prop :=
  ∃ (g : Spec (.of A) ⟶ polynomialP3 (.of A)) (u : Spec (.of A) ⟶ P.scheme)
    (v : Spec (.of A) ⟶ Q.scheme),
    g ≫ projModelToSpec A 3 = 𝟙 _ ∧ u ≫ P.inclusion = g ∧ v ≫ Q.inclusion = g

private theorem exists_equations {R K : Type} [CommRing R] [IsDomain R] [Field K]
    {π : R} {n : ℕ} (hπ : π ≠ 0) (hn : 0 < n)
    {s : Trunc π n →+* K} [IsLocalHom s] (hs : Function.Surjective s)
    (hk : RingHom.ker s = Ideal.span {truncMap π n π}) {L : LineFrame K}
    (P : ProjectiveLineLift s L) :
    ∃ E : LiftedLineEquations s L,
      (E.first : Poly (Trunc π n)) ∈ idealOfClosedSubscheme (grading (Trunc π n)) P.inclusion ∧
      (E.second : Poly (Trunc π n)) ∈ idealOfClosedSubscheme (grading (Trunc π n)) P.inclusion :=
  P.minor.exists_lifted_line_equations π hπ n hn s hs hk P.inclusion P.fibreInclusion P.fibre

end ProjectiveLineLift

namespace Configuration

variable {p : ℕ} {k K R : Type} [Field k] [Field K] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {ι : ZMod p →+* k}

/-- Flat embedded lifts and common sections along the edges give the
two-column lifts used by the numerical incidence obstruction. -/
theorem hasLineLift_of_projectiveLineLifts (D : Configuration ι) (η : k →+* K)
    {red : R →+* K} (hred : Function.Surjective red)
    {π : R} (hπ : Irreducible π) (hredπ : red π = 0) {n : ℕ} (hn : 0 < n)
    (left : ∀ i, ProjectiveLineLift (truncRed red hredπ hn) ((D.leftLine i).map η))
    (right : ∀ L, ProjectiveLineLift (truncRed red hredπ hn) ((D.rightLine L).map η))
    (hEdge : ∀ i L, edge ι i L → (left i).HasCommonSection (right L)) :
    D.HasLineLift η (truncRed red hredπ hn) := by
  classical
  let A := Trunc π n
  let s := truncRed red hredπ hn
  have hs : Function.Surjective s := truncRed_surjective hred hredπ hn
  have hk : RingHom.ker s = Ideal.span {truncMap π n π} := truncRed_ker hred hπ hredπ hn
  have : IsLocalHom s := truncRed_isLocalHom hred hredπ hn
  have : Nontrivial A := s.domain_nontrivial
  have : IsLocalRing A :=
    IsLocalRing.of_surjective' (truncMap π n) Ideal.Quotient.mk_surjective
  choose eL hL₁ hL₂ using fun i => (left i).exists_equations hπ.ne_zero hn hs hk
  choose eR hR₁ hR₂ using fun L => (right L).exists_equations hπ.ne_zero hn hs hk
  refine ⟨fun i => (eL i).frame, fun L => (eR L).frame,
    fun i => (eL i).reduction, fun L => (eR L).reduction, ?_⟩
  intro i L he
  obtain ⟨g, u, v, hg, hu, hv⟩ := hEdge i L he
  have hg' : g ≫ projModelToSpec A 3 = Spec.map (CommRingCat.ofHom (RingHom.id A)) :=
    hg.trans (by simp [A])
  have hmap (C : LineFrame A) : C.map (RingHom.id A) = C := by cases C; rfl
  simpa only [hmap] using (eL i).toLineFormPair.mapped_crosses_of_localPoint
    (eR L).toLineFormPair (RingHom.id A) g hg' (left i).inclusion (right L).inclusion
    u v hu hv (hL₁ i) (hL₂ i) (hR₁ L) (hR₂ L)

/-- Lifting all lines and their marked intersection sections over the
principal truncation forces the marked characteristic to vanish in that
truncation. -/
theorem forces_characteristic_of_projectiveLineLifts (D : Configuration ι) (η : k →+* K)
    {red : R →+* K} (hred : Function.Surjective red)
    {π : R} (hπ : Irreducible π) (hredπ : red π = 0) {n : ℕ} (hn : 0 < n)
    (left : ∀ i, ProjectiveLineLift (truncRed red hredπ hn) ((D.leftLine i).map η))
    (right : ∀ L, ProjectiveLineLift (truncRed red hredπ hn) ((D.rightLine L).map η))
    (hEdge : ∀ i L, edge ι i L → (left i).HasCommonSection (right L)) :
    (p : Trunc π n) = 0 := by
  have := truncRed_isLocalHom hred hredπ hn
  exact Configuration.HasLineLift.forces_characteristic (truncRed_surjective hred hredπ hn)
    (D.hasLineLift_of_projectiveLineLifts η hred hπ hredπ hn left right hEdge)

#print axioms forces_characteristic_of_projectiveLineLifts

end Configuration

end HartshorneC
