module
public import HartshorneC.GeoInterpolate
public import HartshorneC.PinchGeoShortening
public import HartshorneC.DivisorGeoDimension
public import HartshorneC.GeoThreshold

/-! A smooth containing surface over the ground field, in arbitrarily high degree. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology
namespace HartshorneC.Geo
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem shortening (I : Ideal (Poly k)) : (jets p I).Shortening := by
  let _ := noetherianSpace k
  let _ := quasiSober k
  let _ := jacobsonSpace k
  apply (jets p I).shortening_of_inputs (Fact.out : p.Prime).ne_zero
  exact ⟨fun h => closed_ev h.val, closed_rank p I, interpolate p I, vanish_avoid p I⟩

variable {Y : Scheme} [Nonempty Y]
set_option maxHeartbeats 800000 in
theorem containing_surfaces (i : Y ⟶ polynomialP3 (.of (ZMod p))) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ projModelToSpec (ZMod p) 3)] :
    HasContainingSurfaces i := by
  intro N
  let I := idealOfClosedSubscheme (grading (ZMod p)) i
  let P := jets p I
  obtain ⟨n,g,hg⟩ := exists_rank_bound p i (pinchChainBound_projectiveSpace (ZMod p))
    (pinchChainBound_smoothCurve_range i) (mem_range_of_idealOfClosedSubscheme_le i)
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨j,s,_,hs⟩ := P.exists_form_of_shortening hp.ne' (shortening p I) n g
    Set.univ isClosed_univ hg N 1 (by decide)
  let F : grading (ZMod p) ((N + 1 * j) * p + 1) := s.val
  have hjac (x : Space (ZMod p)) : ∃ l : Fin 4,
      pderiv l (F : Poly (ZMod p)) ∉ x.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    apply hs x trivial
    funext l
    exact (ev_zero x _).mpr (h l)
  have hn : (F : Poly (ZMod p)) ≠ 0 := by
    obtain ⟨l,hl⟩ := hjac (i (Classical.arbitrary Y))
    intro he
    rw [he, map_zero] at hl
    exact hl (Ideal.zero_mem _)
  have hdeg := Nat.le_mul_of_pos_right (N + 1 * j) hp
  exact ⟨_,F,by omega,hn,incidenceGeo_smoothSurface_of_primeJacobian i F s.property hjac⟩

#print axioms containing_surfaces
end HartshorneC.Geo
