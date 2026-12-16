module

public import HartshorneC.IncidenceBertiniParameters
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace HartshorneC

open scoped Matrix
open MvPolynomial LineFrame

variable {k K : Type} [Field k] [Field K] [Algebra k K]

namespace LineFrame

/-- Two base-defined intersecting lines have a nonzero common linear
equation over the base field. -/
theorem exists_plane_covector [Infinite k] {A B : LineFrame k} {v : Fin 4 → k}
    (hA : A.independent) (hv : v ≠ 0) (hvA : v ∈ A.frameSpan) (hvB : v ∈ B.frameSpan) :
    ∃ ℓ : Fin 4 → k, ℓ ≠ 0 ∧ linearPolynomial ℓ ∈ A.homogeneousIdeal ∧
      linearPolynomial ℓ ∈ B.homogeneousIdeal := by
  by_cases hBA : B.frameSpan ≤ A.frameSpan
  · obtain ⟨P⟩ := A.nonempty_unitMinor_of_independent hA
    obtain ⟨i, j, hii, hij, hji, hjj, hne⟩ := P.exists_nonpivot_pair
    let ℓ := linearFormCoefficients (P.equation i)
    have hℓi : ℓ i = 1 := by
      simp [ℓ, linearFormCoefficients, P.equation_coeff_of_ne_pivots i i hii hij]
    have hℓ : ℓ ≠ 0 := by
      intro h
      rw [h] at hℓi
      exact zero_ne_one hℓi
    have hEq : linearPolynomial ℓ = (P.equation i : Poly k) := by
      have h := pderiv_homogeneous_one (P.equation i) i
      classical
      apply MvPolynomial.ext
      intro m
      have hq : (P.equation i : Poly k).IsHomogeneous 1 := (P.equation i).property
      by_cases hm : m.degree = 1
      · obtain ⟨l, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp (by exact hm)
        simp [linearPolynomial, ℓ, linearFormCoefficients, coeff_C_mul, coeff_X,
          Finsupp.single_left_inj one_ne_zero]
      · rw [(linearPolynomial_homogeneous _).coeff_eq_zero hm, hq.coeff_eq_zero hm]
    have hMem : linearPolynomial ℓ ∈ A.homogeneousIdeal := hEq ▸ P.lineGradedMap_equation i
    exact ⟨ℓ, hℓ, hMem, (B.mem_homogeneousIdeal_iff _).mpr fun w hw =>
      (A.mem_homogeneousIdeal_iff _).mp hMem w (hBA hw)⟩
  · obtain ⟨M, hM, hU, hV⟩ := exists_pair_coordinates hA hv hvA hvB hBA
    have hInvUnit : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
    let ℓ : Fin 4 → k := M⁻¹ 3
    have hℓ : ℓ ≠ 0 := by
      intro h
      have hdet := Matrix.det_eq_zero_of_row_eq_zero (A := M⁻¹) 3 (congrFun h)
      exact ((Matrix.isUnit_iff_isUnit_det M⁻¹).mp hInvUnit).ne_zero hdet
    have hPair : linearPolynomial ℓ ∈ A.homogeneousIdeal ⊓ B.homogeneousIdeal := by
      rw [← homogeneousIdeal_eq_of_frameSpan_eq hU, ← homogeneousIdeal_eq_of_frameSpan_eq hV,
        transformed_pair_ideal M hM]
      exact Ideal.subset_span (by simp [ℓ])
    exact ⟨ℓ, hℓ, hPair.1, hPair.2⟩

end LineFrame

namespace Configuration

variable {p : ℕ} {ι : ZMod p →+* k}

/-- Each marked line has a rank-two frame. -/
theorem lineByLabel_independent (D : Configuration ι) (a : LineLabel p) :
    (D.lineByLabel a).independent := by
  rcases a with (_ | i) | (b | L)
  · exact independent_star
  · exact independent_join _ _
  · cases b
    · intro s t h
      exact ⟨by simpa [lineByLabel, rightLine, axisU, atCoords] using congrFun h 0,
        by simpa [lineByLabel, rightLine, axisU, atCoords] using congrFun h 1⟩
    · intro s t h
      exact ⟨by simpa [lineByLabel, rightLine, axisV, atCoords] using congrFun h 2,
        by simpa [lineByLabel, rightLine, axisV, atCoords] using congrFun h 3⟩
  · exact independent_graph _ _ _ _

/-- Every common vector of two different families is a scalar multiple
of a vector over the construction field. -/
theorem exists_base_node_vector (D : Configuration ι)
    (i : Option (PrimePoint p)) (J : Bool ⊕ PrimeLine p) {v : Fin 4 → K}
    (hi : v ∈ ((D.leftLine i).map (algebraMap k K)).frameSpan)
    (hJ : v ∈ ((D.rightLine J).map (algebraMap k K)).frameSpan) :
    ∃ w : Fin 4 → k, ∃ a : K, v = a • (algebraMap k K ∘ w) := by
  obtain ⟨s, t, hs⟩ := (((D.leftLine i).map (algebraMap k K)).mem_frameSpan_iff _).mp hi
  obtain ⟨u, z, hu⟩ := (((D.rightLine J).map (algebraMap k K)).mem_frameSpan_iff _).mp hJ
  have he := hs.trans hu.symm
  rcases J with b | j
  · cases b
    · have hzero : t = 0 := by
        cases i
        · simpa [leftLine, rightLine, LineFrame.star, axisU, atCoords, LineFrame.map] using
            congrFun he 2
        · simpa [leftLine, rightLine, LineFrame.join, axisU, atCoords, LineFrame.map] using
            congrFun he 3
      exact ⟨(D.leftLine i).first, s, by simpa [hzero, atCoords, LineFrame.map] using hs.symm⟩
    · have hzero : s = 0 := by
        cases i
        · simpa [leftLine, rightLine, LineFrame.star, axisV, atCoords, LineFrame.map] using
            congrFun he 0
        · simpa [leftLine, rightLine, LineFrame.join, axisV, atCoords, LineFrame.map] using
            congrFun he 1
      exact ⟨(D.leftLine i).second, t, by simpa [hzero, atCoords, LineFrame.map] using hs.symm⟩
  · rcases i with _ | i
    · have hs' : s = u := by
        simpa [leftLine, rightLine, LineFrame.star, graph, atCoords, LineFrame.map] using
          congrFun he 0
      have hz : z = 0 := by
        simpa [leftLine, rightLine, LineFrame.star, graph, atCoords, LineFrame.map] using
          (congrFun he 1).symm
      have ht : t = s * algebraMap k K (D.scale j * D.slope j) := by
        simpa [leftLine, rightLine, LineFrame.star, graph, atCoords, LineFrame.map, hz, ← hs'] using
          congrFun he 2
      refine ⟨![1, 0, D.scale j * D.slope j, 0], s, ?_⟩
      rw [← hs, ht]
      funext r
      fin_cases r <;> simp [leftLine, LineFrame.star, atCoords, LineFrame.map]
    · have hs' : s = z := by
        simpa [leftLine, rightLine, LineFrame.join, graph, atCoords, LineFrame.map] using
          congrFun he 1
      have ht : t = s * algebraMap k K (D.scale j) := by
        simpa [leftLine, rightLine, LineFrame.join, graph, atCoords, LineFrame.map, ← hs'] using
          congrFun he 3
      refine ⟨(D.leftLine (some i)).atCoords 1 (D.scale j), s, ?_⟩
      rw [← hs, ht]
      funext r
      simp [atCoords, LineFrame.map, mul_assoc, mul_add]

/-- At a labelled crossing a point with one coordinate equal to one has all
coordinates in the construction field. -/
theorem exists_base_normalized_node_vector (D : Configuration ι)
    (i : Option (PrimePoint p)) (J : Bool ⊕ PrimeLine p) {v : Fin 4 → K}
    (hi : v ∈ ((D.leftLine i).map (algebraMap k K)).frameSpan)
    (hJ : v ∈ ((D.rightLine J).map (algebraMap k K)).frameSpan)
    (r : Fin 4) (hr : v r = 1) :
    ∃ w : Fin 4 → k, algebraMap k K ∘ w = v := by
  obtain ⟨w, a, h⟩ := D.exists_base_node_vector i J hi hJ
  have he : a * algebraMap k K (w r) = 1 := by
    rw [← hr, h]
    rfl
  have hn : algebraMap k K (w r) ≠ 0 := by
    intro hzero
    simp [hzero] at he
  have ha : a = (algebraMap k K (w r))⁻¹ := by
    apply mul_right_cancel₀ hn
    rw [he, inv_mul_cancel₀ hn]
  refine ⟨(w r)⁻¹ • w, ?_⟩
  rw [h, ha]
  funext j
  simp [Pi.smul_apply, smul_eq_mul]

end Configuration
end HartshorneC
