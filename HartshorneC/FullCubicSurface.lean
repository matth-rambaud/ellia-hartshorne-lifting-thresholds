module

public import HartshorneC.FullSurface
public import HartshorneC.FullCubicConfiguration
public import HartshorneC.IncidencePrimeArrangementSurface

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In every sufficiently large range of degrees there is a prime-field
smooth hypersurface whose cubic base change is labelled by the entire
arrangement, with the canonical ambient pullback square. -/
theorem exists_cubic_labelledSurface (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∃ (d : ℕ) (q : grading (ZMod p) d),
      let a := GradedRingHom.gradedAddHom (polyRed (PrimePlane.primeMap p)) d q
      N ≤ d ∧ (q : Poly (ZMod p)) ≠ 0 ∧ SmoothOfRelativeDimension 2 (surfaceMap q) ∧
      (∃ g : projectiveHypersurface a ⟶ projectiveHypersurface q,
        IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q)
          (modRed (PrimePlane.primeMap p))) ∧
      Nonempty (LabelledSurface (cubicConfiguration p) a) := by
  obtain ⟨d, q, hd, hq, hs, ⟨g, hg⟩, hlines⟩ :=
    PrimePlane.exists_smooth_projectiveHypersurface_containing_arrangement (p := p) N
  let f := PrimePlane.primeMap p
  let a := GradedRingHom.gradedAddHom (polyRed f) d q
  let D := cubicConfiguration p
  have hne : (a : Poly (PrimePlane.CubicField p)) ≠ 0 :=
    ((MvPolynomial.map_injective f f.injective).ne hq).trans_eq (map_zero _)
  have hcont (i : (cubicShape p).LineLabel) (P : (D.lineByLabel i).UnitMinor) :
      ∃ j : polynomialP1 (.of (PrimePlane.CubicField p)) ⟶ projectiveHypersurface a,
        IsClosedImmersion j ∧ j ≫ projectiveHypersurfaceι a = P.embedding := by
    obtain ⟨j, hj⟩ := hlines i P
    have : IsClosedImmersion (j ≫ projectiveHypersurfaceι a) := by
      rw [hj]
      exact P.embedding_isClosedImmersion
    exact ⟨j, IsClosedImmersion.of_comp j (projectiveHypersurfaceι a), hj⟩
  let l : (cubicShape p).LineLabel := .inl none
  obtain ⟨j, -, -⟩ := hcont l (D.pivot l)
  have hS : ArrangementSurface D a :=
    ⟨hne, (nonempty_polynomialP1 _).map j,
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 2) hg hs, hcont⟩
  obtain ⟨w, hw⟩ := projectiveHypersurface_pullback f q
  exact ⟨d, q, hd, hq, hs, ⟨w, hw.flip⟩, hS.labelled⟩

#print axioms exists_cubic_labelledSurface

end HartshorneC.Full
