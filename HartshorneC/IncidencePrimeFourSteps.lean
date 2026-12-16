module

public import HartshorneC.IncidencePrimeCharts
public import HartshorneC.IncidencePrimeSurfacePower

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial
open scoped Matrix

variable {k K α : Type} [Field k] [Field K]

/-- The polynomial-vector restrictions along the marked lines. -/
def primeFormsAdmissible (L : α → LineFrame K) (covector : α → Fin 2 → Fin 4 → K)
    (H : Fin 4 → Poly K) : Prop :=
  ∀ a g, (L a).annihilatesForms (covector a g) H

/-- A correction can change coordinate \(i\) at this point while preserving
the earlier coordinates and all restrictions of lines through the point. -/
def primePointAllows (L : α → LineFrame K) (covector : α → Fin 2 → Fin 4 → K)
    (i : Fin 4) (v : Fin 4 → K) : Prop :=
  ∃ w : Fin 4 → K, (∀ j : Fin 4, (j : ℕ) < i → w j = 0) ∧ w i ≠ 0 ∧
    ∀ a g, v ∈ (L a).frameSpan → covector a g ⬝ᵥ w = 0

/-- The interpolation input to the coordinate induction. The bound is
uniform in the previously chosen form of the same degree. -/
def primeCorrectionExists (L : α → LineFrame K) (covector : α → Fin 2 → Fin 4 → K)
    (f : k →+* K) : Prop :=
  ∀ (T : Finset (Fin 4 → K)) (i : Fin 4),
    (∀ v ∈ T, v ≠ 0 ∧ primePointAllows L covector i v) →
    ∃ B : ℕ, ∀ (D : ℕ), B ≤ D → ∀ F : Poly k, F.IsHomogeneous D →
      ∃ G : Fin 4 → Poly k, (∀ j, (G j).IsHomogeneous D) ∧
        (∀ j : Fin 4, (j : ℕ) < i → G j = 0) ∧
        primeFormsAdmissible L covector (fun j => MvPolynomial.map f (G j)) ∧
        ∀ v ∈ T, eval v (MvPolynomial.map f (F + G i)) ≠ 0

section FourSteps

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {L : α → LineFrame K} {covector : α → Fin 2 → Fin 4 → K}
variable {β : Type} [Fintype β]

theorem exists_primeForms_of_chartCover (f : k →+* K)
    (chart : β → PrimeSurfaceChart L covector)
    (hcover : ∀ v : Fin 4 → K, v ≠ 0 →
      ∃ (r : β) (x : Fin (chart r).dim → K) (c : K), c ≠ 0 ∧
        v = c • (chart r).point x ∧
        ∀ a ∈ (chart r).missed, (chart r).point x ∉ (L a).frameSpan)
    (m : ℕ) (hm : 0 < m)
    (hfixed : ∀ a g j, covector a g j ^ (p ^ m) = covector a g j)
    (hcorrect : primeCorrectionExists L covector f) :
    ∃ (D : ℕ) (H : Fin 4 → Poly k), 0 < D ∧ (∀ j, (H j).IsHomogeneous D) ∧
      primeFormsAdmissible L covector (fun j => MvPolynomial.map f (H j)) ∧
      ∀ v : Fin 4 → K, v ≠ 0 → ∃ j, eval v (MvPolynomial.map f (H j)) ≠ 0 := by
  classical
  have hlift (n : ℕ) (hn : n ≤ 4) :
      ∃ (D : ℕ) (H : Fin 4 → Poly k), 0 < D ∧ (∀ j, (H j).IsHomogeneous D) ∧
        primeFormsAdmissible L covector (fun j => MvPolynomial.map f (H j)) ∧
        ∀ r, (chart r).cutHeight (fun j => MvPolynomial.map f (H j)) n := by
    induction n with
    | zero =>
      refine ⟨1, fun _ => 0, Nat.one_pos, fun _ => isHomogeneous_zero _ _ _, ?_, ?_⟩
      · intro a g
        simp [LineFrame.annihilatesForms]
      · intro r
        exact (chart r).cutHeight_zero _
    | succ n ih =>
      obtain ⟨d, H, hd, hH, hadm, hprev⟩ := ih (by omega)
      let i : Fin 4 := ⟨n, by omega⟩
      let H₀ (j : Fin 4) := MvPolynomial.map f (H j)
      have htest (r : β) : ∃ T : Finset (Fin 4 → K),
          (∀ v ∈ T, v ≠ 0 ∧ primePointAllows L covector i v) ∧
          (primeCoordinatePivot (chart r).values i →
            ∀ Q ∈ ((chart r).cutIdeal H₀ i).minimalPrimes, (chart r).relevant Q →
            ∃ v ∈ T, ∀ G : Poly K, (chart r).substitute G ∈ Q → eval v G = 0) := by
        by_cases hp : primeCoordinatePivot (chart r).values i
        · obtain ⟨T, hT, hQ⟩ := (chart r).exists_witnesses H₀ i
          refine ⟨T, ?_, fun _ => hQ⟩
          intro v hv
          obtain ⟨w, hw, hwi⟩ := hp
          exact ⟨(hT v hv).1, w, hw.2, hwi, fun a g hav =>
            (chart r).values_annihilate a (fun ha => (hT v hv).2 a ha hav) g w hw.1⟩
        · exact ⟨∅, by simp, fun h => (hp h).elim⟩
      choose T hT using htest
      let S : Finset (Fin 4 → K) := Finset.univ.biUnion T
      have hS (v : Fin 4 → K) (hv : v ∈ S) : v ≠ 0 ∧ primePointAllows L covector i v := by
        obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp hv
        exact (hT r).1 v hvr
      obtain ⟨B, hB⟩ := hcorrect S i hS
      let q := p ^ m
      let e := q ^ B
      have hq : 1 < q := Nat.one_lt_pow (Nat.ne_of_gt hm) (Fact.out : p.Prime).one_lt
      have hD : B ≤ d * e := (Nat.lt_pow_self hq).le.trans (Nat.le_mul_of_pos_left e hd)
      have hfix (a : α) (g : Fin 2) (j : Fin 4) (s : ℕ) :
          covector a g j ^ (q ^ s) = covector a g j := by
        induction s with
        | zero => simp
        | succ s ih => rw [pow_succ, pow_mul, ih, hfixed]
      obtain ⟨G, hG, hG₀, hGadm, hGeval⟩ := hB (d * e) hD (H i ^ e) ((hH i).pow e)
      let H₁ (j : Fin 4) := H j ^ e + G j
      have hmap (j : Fin 4) : MvPolynomial.map f (H₁ j) =
          H₀ j ^ e + MvPolynomial.map f (G j) := by
        simp only [H₁, H₀, map_add, map_pow]
      refine ⟨d * e, H₁, Nat.mul_pos hd (pow_pos (by omega) _),
        fun j => ((hH j).pow e).add (hG j), ?_, ?_⟩
      · intro a g
        simp only [hmap]
        apply (L a).annihilatesForms_add _ _ _ _ (hGadm a g)
        change (L a).annihilatesForms (covector a g) (fun j => H₀ j ^ (q ^ B))
        rw [show q ^ B = p ^ (m * B) from (pow_mul _ _ _).symm]
        exact (L a).annihilatesForms_pow _ _ (hadm a g) (m * B) (fun j => by
          rw [pow_mul]
          exact hfix a g j B)
      · intro r
        apply (chart r).cutHeight_step H₀ _ i e (hprev r)
        · intro j hj
          rw [hmap, hG₀ j hj, map_zero, add_zero]
        · intro hp Q hQ hrel hmem
          obtain ⟨v, hv, hzero⟩ := (hT r).2 hp Q hQ hrel
          have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hv⟩
          exact hGeval v hvS (hzero _ hmem)
  obtain ⟨d, H, hd, hH, hadm, hh⟩ := hlift 4 le_rfl
  refine ⟨d, H, hd, hH, hadm, ?_⟩
  intro v hv
  obtain ⟨r, x, c, hc, he, hmiss⟩ := hcover v hv
  obtain ⟨j, hj⟩ := (chart r).exists_nonvanishing_coordinate _ (hh r) x hmiss
  refine ⟨j, ?_⟩
  rw [he, ((hH j).map f).eval_smul]
  exact mul_ne_zero (pow_ne_zero d hc) hj

end FourSteps

end HartshorneC
