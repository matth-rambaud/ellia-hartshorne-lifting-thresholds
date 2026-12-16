module

public import HartshorneC.IncidenceInterpolation
public import HartshorneC.Configuration
public import HartshorneC.IncidenceAdapted
public import HartshorneC.PinchLineAlgebra
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public noncomputable section

namespace HartshorneC

open scoped Matrix
open MvPolynomial BigOperators

variable {K : Type} [Field K]

/-- The linear polynomial determined by a covector. -/
def linearPolynomial (a : Fin 4 → K) : Poly K :=
  ∑ i, C (a i) * X i

theorem linearPolynomial_homogeneous (a : Fin 4 → K) :
    (linearPolynomial a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ i)

@[simp] theorem eval_linearPolynomial (a v : Fin 4 → K) :
    eval v (linearPolynomial a) = a ⬝ᵥ v := by
  simp [linearPolynomial, dotProduct]

namespace LineFrame

/-- The homogeneous ideal of the parametrized line. -/
def homogeneousIdeal (L : LineFrame K) : Ideal (Poly K) :=
  RingHom.ker L.lineGradedMap.toRingHom

/-- The vector-space span of the two frame columns. -/
def frameSpan (L : LineFrame K) : Submodule K (Fin 4 → K) :=
  LinearMap.range L.matrix.mulVecLin

theorem mem_frameSpan_iff (L : LineFrame K) (z : Fin 4 → K) :
    z ∈ L.frameSpan ↔ ∃ s t : K, L.atCoords s t = z := by
  constructor
  · rintro ⟨v, h⟩
    exact ⟨v 0, v 1, (L.matrix_apply_coords v).symm.trans h⟩
  · rintro ⟨s, t, h⟩
    exact ⟨![s, t], (L.matrix_apply_coords ![s, t]).trans h⟩

theorem first_mem_frameSpan (L : LineFrame K) : L.first ∈ L.frameSpan :=
  (L.mem_frameSpan_iff _).mpr ⟨1, 0, by simp [atCoords]⟩

theorem second_mem_frameSpan (L : LineFrame K) : L.second ∈ L.frameSpan :=
  (L.mem_frameSpan_iff _).mpr ⟨0, 1, by simp [atCoords]⟩

theorem eval_lineGradedMap (L : LineFrame K) (s t : K) (q : Poly K) :
    eval ![s, t] (L.lineGradedMap q) = eval (L.atCoords s t) q := by
  change eval ![s, t] (eval₂ C L.coordImage q) = _
  rw [eval_eval₂]
  have hC : (eval ![s, t]).comp (C : K →+* MvPolynomial (Fin 2) K) = RingHom.id K := by
    ext a
    simp
  rw [hC, eval₂_id]
  have hp : (fun i => eval ![s, t] (L.coordImage i)) = L.atCoords s t := by
    funext j
    simp [coordImage, atCoords, mul_comm]
  rw [hp]

theorem homogeneousIdeal_le_eval_ker (L : LineFrame K) {z : Fin 4 → K}
    (hz : z ∈ L.frameSpan) : L.homogeneousIdeal ≤ RingHom.ker (eval z) := by
  obtain ⟨s, t, rfl⟩ := (L.mem_frameSpan_iff z).mp hz
  intro q hq
  change L.lineGradedMap q = 0 at hq
  change eval (L.atCoords s t) q = 0
  rw [← L.eval_lineGradedMap s t q, hq, map_zero]

theorem lineGradedMap_linearPolynomial (L : LineFrame K) (a : Fin 4 → K) :
    L.lineGradedMap (linearPolynomial a) =
      C (a ⬝ᵥ L.first) * X 0 + C (a ⬝ᵥ L.second) * X 1 := by
  change L.lineGradedMap.toRingHom (linearPolynomial a) = _
  simp only [linearPolynomial, map_sum, map_mul]
  change ∑ i, L.lineGradedMap (C (a i)) * L.lineGradedMap (X i) = _
  simp only [lineGradedMap_C, lineGradedMap_X, coordImage, mul_add, Finset.sum_add_distrib]
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, dotProduct]

theorem exists_separatingLinearPolynomial (L : LineFrame K) (z : Fin 4 → K)
    (hz : z ∉ L.frameSpan) :
    ∃ ℓ ∈ L.homogeneousIdeal, ℓ.IsHomogeneous 1 ∧ eval z ℓ ≠ 0 := by
  have hex : ∃ f : Module.Dual K (Fin 4 → K), f ∈ L.frameSpan.dualAnnihilator ∧ f z ≠ 0 := by
    by_contra! h
    exact hz ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L.frameSpan z).mp h)
  obtain ⟨f, hf, hz⟩ := hex
  let a := (dotProductEquiv K (Fin 4)).symm f
  have ha (v : Fin 4 → K) : a ⬝ᵥ v = f v := by
    change dotProductEquiv K (Fin 4) a v = _
    simp [a]
  refine ⟨linearPolynomial a, ?_, linearPolynomial_homogeneous a, ?_⟩
  · change L.lineGradedMap (linearPolynomial a) = 0
    have hf' := (Submodule.mem_dualAnnihilator f).mp hf
    rw [L.lineGradedMap_linearPolynomial, ha, ha, hf' L.first L.first_mem_frameSpan,
      hf' L.second L.second_mem_frameSpan]
    simp
  · simpa [ha] using hz

theorem skew_no_common_vector {A B : LineFrame K} (h : A.skew B) {v : Fin 4 → K}
    (hv : v ≠ 0) (hA : v ∈ A.frameSpan) (hB : v ∈ B.frameSpan) : False := by
  obtain ⟨s, t, hst⟩ := (A.mem_frameSpan_iff _).mp hA
  obtain ⟨u, w, huw⟩ := (B.mem_frameSpan_iff _).mp hB
  obtain ⟨rfl, rfl, -, -⟩ := h s t u w (hst.trans huw.symm)
  exact hv (by simpa [atCoords] using hst.symm)

end LineFrame

namespace Configuration

open LineFrame

variable {p : ℕ} {ι : ZMod p →+* K}

/-- The line labels in both families of the configuration. -/
abbrev LineLabel (p : ℕ) := Option (PrimePoint p) ⊕ (Bool ⊕ PrimeLine p)

/-- The labels of the crossings of the configuration. -/
abbrev NodeLabel (ι : ZMod p →+* K) :=
  {z : Option (PrimePoint p) × (Bool ⊕ PrimeLine p) // edge ι z.1 z.2}

def lineByLabel (D : Configuration ι) : LineLabel p → LineFrame K :=
  Sum.elim D.leftLine D.rightLine

private theorem left_independent (D : Configuration ι) (i : Option (PrimePoint p)) :
    (D.leftLine i).independent := by
  cases i
  · exact independent_star
  · exact independent_join _ _

theorem exists_node_vector (D : Configuration ι) (n : NodeLabel ι) :
    ∃ v : Fin 4 → K, v ≠ 0 ∧ v ∈ (D.leftLine n.1.1).frameSpan ∧
      v ∈ (D.rightLine n.1.2).frameSpan := by
  obtain ⟨s, t, u, w, hst, h⟩ := (D.crosses_iff_edge n.1.1 n.1.2).mpr n.2
  refine ⟨(D.leftLine n.1.1).atCoords s t, ?_, ?_, ?_⟩
  · intro hzero
    obtain ⟨hs, ht⟩ := D.left_independent n.1.1 s t hzero
    exact hst.elim (fun h => h.ne_zero hs) (fun h => h.ne_zero ht)
  · exact ((D.leftLine n.1.1).mem_frameSpan_iff _).mpr ⟨s, t, rfl⟩
  · exact ((D.rightLine n.1.2).mem_frameSpan_iff _).mpr ⟨u, w, h.symm⟩

/-- A nonzero homogeneous vector representing the labelled crossing. -/
def nodeVector (D : Configuration ι) (n : NodeLabel ι) : Fin 4 → K :=
  (exists_node_vector D n).choose

theorem nodeVector_ne_zero (D : Configuration ι) (n : NodeLabel ι) : D.nodeVector n ≠ 0 :=
  (D.exists_node_vector n).choose_spec.1

theorem nodeVector_mem_left (D : Configuration ι) (n : NodeLabel ι) :
    D.nodeVector n ∈ (D.leftLine n.1.1).frameSpan :=
  (D.exists_node_vector n).choose_spec.2.1

theorem nodeVector_mem_right (D : Configuration ι) (n : NodeLabel ι) :
    D.nodeVector n ∈ (D.rightLine n.1.2).frameSpan :=
  (D.exists_node_vector n).choose_spec.2.2

theorem nodeVector_not_mem_other (D : Configuration ι) (n : NodeLabel ι) (a : LineLabel p)
    (h₁ : a ≠ .inl n.1.1) (h₂ : a ≠ .inr n.1.2) :
    D.nodeVector n ∉ (D.lineByLabel a).frameSpan := by
  intro h
  rcases a with i | j
  · exact skew_no_common_vector (D.left_skew (fun he => h₁ (congrArg Sum.inl he)))
      (D.nodeVector_ne_zero n) h (D.nodeVector_mem_left n)
  · exact skew_no_common_vector (D.right_skew (fun he => h₂ (congrArg Sum.inr he)))
      (D.nodeVector_ne_zero n) h (D.nodeVector_mem_right n)

/-- The concrete arrangement and its crossing points satisfy all of the
hypotheses of the homogeneous interpolation construction. -/
def nodeInterpolationData (D : Configuration ι) :
    NodeInterpolationData K (LineLabel p) (NodeLabel ι) where
  lineIdeal a := (D.lineByLabel a).homogeneousIdeal
  point := D.nodeVector
  branch₁ n := .inl n.1.1
  branch₂ n := .inr n.1.2
  distinct _ := Sum.inl_ne_inr
  separator n a h₁ h₂ :=
    (D.lineByLabel a).exists_separatingLinearPolynomial (D.nodeVector n)
      (D.nodeVector_not_mem_other n a h₁ h₂)
  padding n := by
    have hex : ∃ i, D.nodeVector n i ≠ 0 := by
      by_contra! h
      exact D.nodeVector_ne_zero n (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨X i, isHomogeneous_X _ _, by simpa using hi⟩
  offNode n q hnq := by
    by_cases h : q.1.1 = n.1.1
    · have h' : q.1.2 ≠ n.1.2 := by
        intro he
        exact hnq (Subtype.ext (Prod.ext h he)).symm
      exact ⟨.inr q.1.2, Sum.inr_ne_inl, fun he => h' (Sum.inr.inj he),
        (D.rightLine q.1.2).homogeneousIdeal_le_eval_ker (D.nodeVector_mem_right q)⟩
    · exact ⟨.inl q.1.1, fun he => h (Sum.inl.inj he), Sum.inl_ne_inr,
        (D.leftLine q.1.1).homogeneousIdeal_le_eval_ker (D.nodeVector_mem_left q)⟩

end Configuration
end HartshorneC
