module
public import HartshorneC.GeoMatrix
public import HartshorneC.PinchGeoJetRecursion
public import HartshorneC.IncidenceGeoPrimePoint
public import HartshorneC.IncidenceGeoJets

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace HartshorneC.Geo
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k]
abbrev Space (k : Type) [Field k] := ProjectiveSpectrum (grading k)
abbrev K (x : Space k) := FractionRing (Poly k ⧸ x.asHomogeneousIdeal.toIdeal)
def ev (x : Space k) : Poly k →+* K x :=
  (algebraMap (projectivePointRing x) (K x)).comp (Ideal.Quotient.mk _)

theorem ev_zero (x : Space k) (F : Poly k) :
    ev x F = 0 ↔ F ∈ x.asHomogeneousIdeal.toIdeal := by
  unfold ev
  rw [RingHom.comp_apply, ← map_zero (algebraMap (projectivePointRing x) (K x)),
    (IsFractionRing.injective _ _).eq_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem closed_ev (F : Poly k) : IsClosed {x : Space k | ev x F = 0} := by
  simp_rw [ev_zero]
  convert ProjectiveSpectrum.isClosed_zeroLocus (grading k) {F} using 1
  ext x
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  rfl

variable (p : ℕ) [CharP k p] (I : Ideal (Poly k))

def jets : PinchWeightedJets p (Space k) K (fun x => Fin 4 → K x) where
  Weight e := grading k e
  Form d := {F : grading k (d * p + 1) // (F : Poly k) ∈ I}
  value h x := ev x h
  jet s x j := ev x (pderiv j s.val.val)
  weightPow h e := ⟨h.val ^ e, IsHomogeneous.pow h.property e⟩
  value_weightPow h e x := map_pow _ _ _
  formZero d := ⟨0, I.zero_mem⟩
  jet_formZero d x := by
    funext j
    change ev x (pderiv j 0) = 0
    rw [map_zero, map_zero]
  formAdd s t := ⟨s.val + t.val, I.add_mem s.property t.property⟩
  jet_formAdd s t x := by
    funext j
    change ev x (pderiv j (s.val.val + t.val.val)) = _ + _
    rw [map_add, map_add]
  powSmul {d e} h s := ⟨⟨h.val ^ p * s.val.val, by
    have hh := IsHomogeneous.mul (IsHomogeneous.pow h.property p) s.val.property
    rw [show e * p + (d * p + 1) = (d + e) * p + 1 by ring] at hh
    exact hh⟩, I.mul_mem_left _ s.property⟩
  jet_powSmul h s x := by
    funext j
    change ev x (pderiv j (h.val ^ p * s.val.val)) =
      ev x h.val ^ p * ev x (pderiv j s.val.val)
    have hp : pderiv j (h.val ^ p) = 0 := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (Poly k), CharP.cast_eq_zero, zero_smul]
    rw [pderiv_mul, hp, zero_mul, zero_add, map_mul, map_pow]

theorem closed_matrix_rank {n : ℕ} (A : Matrix (Fin n) (Fin 4) (Poly k)) (r : ℕ) :
    IsClosed {x : Space k | (A.map (ev x)).rank ≤ r} := by
  simp_rw [matrix_rank_le_iff]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun d => isClosed_iInter fun _ =>
    isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have h := closed_ev (A.submatrix i j).det
  simp_rw [RingHom.map_det] at h
  exact h

set_option maxHeartbeats 250000 in
theorem closed_rank {n : ℕ} (g : Fin n → (jets p I).WeightedForm) (r : ℕ) :
    IsClosed {x : Space k | Module.finrank (K x) ((jets p I).span g x) ≤ r} := by
  let A : Matrix (Fin n) (Fin 4) (Poly k) := Matrix.of fun i j =>
    pderiv j (g i).2.val.val
  have he (x : Space k) : Module.finrank (K x) ((jets p I).span g x) =
      (A.map (ev x)).rank := (A.map (ev x)).finrank_span_range_row
  simp_rw [he]
  exact closed_matrix_rank A r

#print axioms closed_rank
end HartshorneC.Geo
