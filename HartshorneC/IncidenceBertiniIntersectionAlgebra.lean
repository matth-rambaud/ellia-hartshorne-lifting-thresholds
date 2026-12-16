module

public import HartshorneC.IncidenceBertiniNodeData
public import HartshorneC.IncidenceBertiniParameters
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open MvPolynomial
open scoped Matrix

namespace HartshorneC.LineFrame

variable {k S : Type} [Field k] [CommRing S]

theorem UnitMinor.exists_atCoords_map_of_eval₂_equations {A : LineFrame k}
    (P : A.UnitMinor) (f : k →+* S) (v : Fin 4 → S)
    (h : ∀ i, eval₂ f v (P.equation i : Poly k) = 0) :
    ∃ a b, (A.map f).atCoords a b = v := by
  refine ⟨eval₂ f v (P.firstForm : Poly k), eval₂ f v (P.secondForm : Poly k), ?_⟩
  funext i
  have hi := h i
  change eval₂Hom f v (X i - C (A.first i) * (P.firstForm : Poly k) -
    C (A.second i) * (P.secondForm : Poly k)) = 0 at hi
  simp only [map_sub, map_mul, eval₂Hom_C, eval₂Hom_X', coe_eval₂Hom] at hi
  change eval₂ f v (P.firstForm : Poly k) * f (A.first i) +
    eval₂ f v (P.secondForm : Poly k) * f (A.second i) = v i
  linear_combination -hi

theorem atCoords_map_ringHom (A : LineFrame k) (f : k →+* S) (s t : k) :
    (A.map f).atCoords (f s) (f t) = f ∘ A.atCoords s t := by
  ext i
  simp [LineFrame.atCoords, LineFrame.map]

theorem exists_atCoords_map_of_frameSpan_le {A B : LineFrame k} (h : A.frameSpan ≤ B.frameSpan)
    (f : k →+* S) (a b : S) :
    ∃ c d, (B.map f).atCoords c d = (A.map f).atCoords a b := by
  obtain ⟨s, t, hs⟩ := (B.mem_frameSpan_iff _).mp (h A.first_mem_frameSpan)
  obtain ⟨u, w, hu⟩ := (B.mem_frameSpan_iff _).mp (h A.second_mem_frameSpan)
  have hfirst := (atCoords_map_ringHom B f s t).trans (congrArg (f ∘ ·) hs)
  have hsecond := (atCoords_map_ringHom B f u w).trans (congrArg (f ∘ ·) hu)
  refine ⟨a * f s + b * f u, a * f t + b * f w, ?_⟩
  funext i
  change _ = a * (f ∘ A.first) i + b * (f ∘ A.second) i
  rw [← congrFun hfirst i, ← congrFun hsecond i]
  simp only [atCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem atCoords_transform_matrix (A : LineFrame S) (M : Matrix (Fin 4) (Fin 4) S) (a b : S) :
    (A.transform M).atCoords a b = M *ᵥ A.atCoords a b := by
  calc
    _ = (A.transform M).matrix *ᵥ ![a, b] := (matrix_apply_coords _ ![a, b]).symm
    _ = _ := by rw [matrix_transform, ← Matrix.mulVec_mulVec, matrix_apply_coords]; rfl

/-- The common vectors of two distinct crossing lines are multiples of a
given nonzero crossing vector over every coefficient algebra. -/
theorem common_frameSpan_map_eq_smul {A B : LineFrame k} (hA : A.independent)
    {w : Fin 4 → k} (hw : w ≠ 0) (hwA : w ∈ A.frameSpan) (hwB : w ∈ B.frameSpan)
    (hBA : ¬ B.frameSpan ≤ A.frameSpan) (f : k →+* S)
    {v : Fin 4 → S} (hvA : ∃ a b, (A.map f).atCoords a b = v)
    (hvB : ∃ a b, (B.map f).atCoords a b = v) :
    ∃ a : S, v = a • (f ∘ w) := by
  obtain ⟨M, hM, hMA, hMB⟩ := exists_pair_coordinates hA hw hwA hwB hBA
  have common {L : Type} [CommRing L] (g : k →+* L) {x : Fin 4 → L}
      (hxA : ∃ a b, (A.map g).atCoords a b = x)
      (hxB : ∃ a b, (B.map g).atCoords a b = x) :
      ∃ c : L, x = c • (g ∘ (M *ᵥ (axisU (R := k)).first)) := by
    obtain ⟨a₀, b₀, h₀⟩ := hxA
    obtain ⟨c₀, d₀, h₁⟩ := hxB
    obtain ⟨a, b, ha⟩ := exists_atCoords_map_of_frameSpan_le (le_of_eq hMA.symm) g a₀ b₀
    obtain ⟨c, d, hc⟩ := exists_atCoords_map_of_frameSpan_le (le_of_eq hMB.symm) g c₀ d₀
    rw [map_transform, atCoords_transform_matrix] at ha hc
    have he := Matrix.mulVec_injective_of_isUnit (hM.map g.mapMatrix)
      (ha.trans (h₀.trans (h₁.symm.trans hc.symm)))
    have hb : b = 0 := by
      simpa [axisU, star, LineFrame.map, atCoords] using congrFun he 1
    have hfirst : M.map g *ᵥ ((axisU (R := k)).map g).first =
        g ∘ (M *ᵥ (axisU (R := k)).first) := by
      funext i
      exact (g.map_mulVec _ _ i).symm
    refine ⟨a, ?_⟩
    rw [← h₀, ← ha, hb, hfirst.symm]
    simp [atCoords, Matrix.mulVec_smul]
  have hwA' : ∃ a b, (A.map (RingHom.id k)).atCoords a b = w := (A.mem_frameSpan_iff _).mp hwA
  have hwB' : ∃ a b, (B.map (RingHom.id k)).atCoords a b = w := (B.mem_frameSpan_iff _).mp hwB
  obtain ⟨b, hb⟩ := common (RingHom.id k) hwA' hwB'
  have hb' : b ≠ 0 := by
    intro hb0
    exact hw (by simpa [hb0] using hb)
  obtain ⟨a, ha⟩ := common f hvA hvB
  refine ⟨a * f b⁻¹, ?_⟩
  funext i
  rw [ha]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [show w i = b * (M *ᵥ (axisU (R := k)).first) i from congrFun hb i,
    map_mul, ← mul_assoc, mul_assoc a, ← map_mul, inv_mul_cancel₀ hb', map_one, mul_one]

theorem skew_of_not_crosses {A B : LineFrame k} (hB : B.independent)
    (h : ¬ A.crosses B) : A.skew B := by
  intro a b c d he
  have hzeros : a = 0 ∧ b = 0 := by
    by_contra hn
    exact h ⟨a, b, c, d, by simpa only [isUnit_iff_ne_zero] using not_and_or.mp hn, he⟩
  have hr : B.atCoords c d = 0 := by simpa [hzeros.1, hzeros.2, atCoords] using he.symm
  exact ⟨hzeros.1, hzeros.2, hB _ _ hr⟩

end HartshorneC.LineFrame
