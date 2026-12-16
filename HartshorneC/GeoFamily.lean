module
public import HartshorneC.GeoDirections
public import HartshorneC.IncidenceGeoCover
public import HartshorneC.IncidenceGeoJacobian

@[expose] public noncomputable section
open TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology
namespace HartshorneC.Geo
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {Y : Scheme} (i : Y ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
  [SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3)]

theorem noetherianSpace (k : Type) [Field k] : NoetherianSpace (Space k) := by
  let : IsLocallyNoetherian (polynomialP3 (.of k)) := LocallyOfFiniteType.isLocallyNoetherian (projModelToSpec k 3)
  let : IsNoetherian (polynomialP3 (.of k)) := ⟨⟩
  exact inferInstanceAs (NoetherianSpace (polynomialP3 (.of k)))

theorem jacobsonSpace (k : Type) [Field k] : JacobsonSpace (Space k) := by
  exact LocallyOfFiniteType.jacobsonSpace (projModelToSpec k 3)

theorem quasiSober (k : Type) [Field k] : QuasiSober (Space k) := by
  exact inferInstanceAs (QuasiSober (polynomialP3 (.of k)))

theorem exists_rank_bound
    (hd : PinchChainBound (Set.univ : Set (Space k)) 4)
    (hy : PinchChainBound (Set.range i) 2)
    (hmem : ∀ x : Space k, idealOfClosedSubscheme (grading k) i ≤ x.asHomogeneousIdeal.toIdeal →
      x ∈ Set.range i) :
    let P := jets p (idealOfClosedSubscheme (grading k) i)
    ∃ (n : ℕ) (g : Fin n → P.WeightedForm), P.RankBound Set.univ g := by
  let _ := noetherianSpace k
  let I := idealOfClosedSubscheme (grading k) i
  let P := jets p I
  have hloc : ∀ x : Space k, ∃ (n : ℕ) (g : Fin n → P.WeightedForm),
      2 ≤ Module.finrank (K x) (P.span g x) ∧
        (x ∉ Set.range i → 4 ≤ Module.finrank (K x) (P.span g x)) := by
    intro x
    by_cases h : I ≤ x.asHomogeneousIdeal.toIdeal
    · obtain ⟨g,hg⟩ := on_curve p i x h
      exact ⟨2,g,hg.ge,fun hx => (hx (hmem x h)).elim⟩
    · obtain ⟨g,hg⟩ := off_curve p i x h
      exact ⟨4,g,le_trans (by decide : 2 ≤ 4) hg.ge,fun _ => hg.ge⟩
  obtain ⟨n,g,hg⟩ := P.exists_globalRankFamily (Set.range i) (closed_rank p I) hloc
  refine ⟨n,g,?_⟩
  intro r x hx t ht
  rw [← hx.2]
  by_cases h : x ∈ Set.range i
  · exact (hy x h t ht).trans_le (hg x).1
  · exact (hd x trivial t ht).trans_le ((hg x).2 h)

#print axioms exists_rank_bound
end HartshorneC.Geo
