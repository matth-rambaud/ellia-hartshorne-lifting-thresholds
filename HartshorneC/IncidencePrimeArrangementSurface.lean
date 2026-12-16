module

public import HartshorneC.IncidencePrimeSurfaceExistence
public import HartshorneC.PrimePlaneConfiguration

@[expose] public noncomputable section

namespace HartshorneC.PrimePlane

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

variable {p : ℕ} [Fact p.Prime]

/-- In every prime characteristic, the full cubic-field line arrangement
lies on smooth surfaces of arbitrarily large degree defined over the prime
field. The line embeddings factor through its base change to the cubic field. -/
theorem exists_smooth_projectiveHypersurface_containing_arrangement (N : ℕ) :
    ∃ (D : ℕ) (q : grading (ZMod p) D),
      let qK := GradedRingHom.gradedAddHom (polyRed (primeMap p)) D q
      N ≤ D ∧ (q : Poly (ZMod p)) ≠ 0 ∧
      SmoothOfRelativeDimension 2 (projectiveHypersurfaceι q ≫ projModelToSpec (ZMod p) 3) ∧
      (∃ h : projectiveHypersurface qK ⟶ projectiveHypersurface q,
        IsPullback h (projectiveHypersurfaceι qK ≫ projModelToSpec (CubicField p) 3)
          (projectiveHypersurfaceι q ≫ projModelToSpec (ZMod p) 3)
          (Spec.map (CommRingCat.ofHom (primeMap p)))) ∧
      ∀ a : Label p (CubicField p), ∀ P : (line a).UnitMinor,
        ∃ j : polynomialP1 (.of (CubicField p)) ⟶ projectiveHypersurface qK,
          j ≫ projectiveHypersurfaceι qK = P.embedding := by
  classical
  let K := CubicField p
  let E := AlgebraicClosure K
  let L : Label p K → LineFrame K := line
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Fintype (Label p K) := Fintype.ofFinite _
  have : CharP E p := charP_of_injective_ringHom (algebraMap K E).injective p
  have hF (a : Label p K) : ∃ b, (L a).map (frobenius K p) = L b :=
    ⟨_, line_map_frobenius a⟩
  have hTriple (v : Fin 4 → E) (hv : v ≠ 0) (a b c : Label p K)
      (ha : v ∈ ((L a).map (algebraMap K E)).frameSpan)
      (hb : v ∈ ((L b).map (algebraMap K E)).frameSpan)
      (hc : v ∈ ((L c).map (algebraMap K E)).frameSpan) : a = b ∨ a = c ∨ b = c := by
    by_contra! h
    exact hv (no_triple_map (algebraMap K E) h.1 h.2.1 h.2.2 ha hb hc)
  obtain ⟨d, H, hd, hH, hadm, hZ⟩ := exists_primeSurfaceForms_of_frobeniusStable
    (E := E) L hF (line_map_independent (algebraMap K E))
    (line_map_frameSpan_injective (algebraMap K E)) hTriple
  exact exists_primeForm_smooth_projectiveHypersurface_large L (primeMap p) H hH hd hadm hZ N

/-- The labels of the marked configuration inside the full arrangement. -/
def markedLabel (b : CubicBasis p) : Configuration.LineLabel p ↪ Label p (CubicField p) :=
  Function.Embedding.sumMap (leftMark b) (rightMark b)

theorem markedConfiguration_lineByLabel (b : CubicBasis p) (a : Configuration.LineLabel p) :
    (markedConfiguration b).lineByLabel a = line (markedLabel b a) := by
  rcases a with a | a
  · exact markedConfiguration_leftLine b a
  · exact markedConfiguration_rightLine b a

/-- The marked configuration inherits the same prime-field smooth surfaces. -/
theorem exists_smooth_projectiveHypersurface_containing_marked_configuration
    (b : CubicBasis p) (N : ℕ) :
    ∃ (D : ℕ) (q : grading (ZMod p) D),
      let qK := GradedRingHom.gradedAddHom (polyRed (primeMap p)) D q
      N ≤ D ∧ (q : Poly (ZMod p)) ≠ 0 ∧
      SmoothOfRelativeDimension 2 (projectiveHypersurfaceι q ≫ projModelToSpec (ZMod p) 3) ∧
      (∃ h : projectiveHypersurface qK ⟶ projectiveHypersurface q,
        IsPullback h (projectiveHypersurfaceι qK ≫ projModelToSpec (CubicField p) 3)
          (projectiveHypersurfaceι q ≫ projModelToSpec (ZMod p) 3)
          (Spec.map (CommRingCat.ofHom (primeMap p)))) ∧
      ∀ a (P : ((markedConfiguration b).lineByLabel a).UnitMinor),
        ∃ j : polynomialP1 (.of (CubicField p)) ⟶ projectiveHypersurface qK,
          j ≫ projectiveHypersurfaceι qK = P.embedding := by
  obtain ⟨D, q, hD, hq, hs, hpullback, hlines⟩ :=
    exists_smooth_projectiveHypersurface_containing_arrangement (p := p) N
  refine ⟨D, q, hD, hq, hs, hpullback, fun a => ?_⟩
  have h := hlines (markedLabel b a)
  rwa [← markedConfiguration_lineByLabel b a] at h

end HartshorneC.PrimePlane
