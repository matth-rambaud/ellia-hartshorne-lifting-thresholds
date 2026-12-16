module
public import HartshorneC.GeoFamily
public import HartshorneC.IncidenceGeoAvoid

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace HartshorneC.Geo
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] (p : ℕ) [CharP k p] (I : Ideal (Poly k))

theorem interpolate (T : Finset (Space k)) (hT : ∀ x ∈ T, IsClosed ({x} : Set (Space k))) :
    ∃ B, ∀ d ≥ B, ∀ c : Space k → Prop, ∃ a : (jets p I).Weight d,
      ∀ x ∈ T, ((jets p I).value a x = 0 ↔ c x) := by
  classical
  choose B hB using fun U : Finset (Space k) =>
    incidenceGeo_exists_homogeneous_prescribedSupport ∅ isClosed_empty T hT
      (fun x => x ∈ U) (by simp)
  refine ⟨T.powerset.sup B, fun d hd c => ?_⟩
  let U := T.filter fun x => ¬ c x
  have hU : U ∈ T.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  obtain ⟨F,hF,_,h⟩ := hB U d ((Finset.le_sup hU).trans hd)
  refine ⟨⟨F,hF⟩,fun x hx => ?_⟩
  change ev x F = 0 ↔ c x
  rw [ev_zero, ← not_iff_not, h x hx]
  simp [U,hx]

theorem vanish_avoid (D : Set (Space k)) (hD : IsClosed D) (T : Finset (Space k))
    (hT : ∀ x ∈ T, IsClosed ({x} : Set (Space k)) ∧ x ∉ D) :
    ∃ B, ∀ d ≥ B, ∃ a : (jets p I).Weight d,
      (∀ x ∈ D, (jets p I).value a x = 0) ∧ ∀ x ∈ T, (jets p I).value a x ≠ 0 := by
  obtain ⟨B,hB⟩ := incidenceGeo_exists_homogeneous_avoiding D hD T
    (fun x hx => (hT x hx).1) (fun x hx => (hT x hx).2)
  refine ⟨B,fun d hd => ?_⟩
  obtain ⟨F,hF,hz,hn⟩ := hB d hd
  exact ⟨⟨F,hF⟩,fun x hx => (ev_zero x F).mpr (hz x hx),
    fun x hx => mt (ev_zero x F).mp (hn x hx)⟩

#print axioms interpolate
#print axioms vanish_avoid
end HartshorneC.Geo
