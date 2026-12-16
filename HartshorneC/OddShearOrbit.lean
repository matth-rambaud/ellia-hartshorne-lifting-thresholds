module

public import HartshorneC.OddShear

/-! Disjointness throughout an even Frobenius orbit from finitely many
polynomial bounds on bad shear parameters. -/
public section
open MvPolynomial
namespace HartshorneC.OddGrid

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}

theorem avoid_shear_differences (p r : ℕ) [Fact p.Prime] [CharP k p] (hr : 0 < r)
    (Q : Fin r → MvPolynomial (Fin d) k) (hne : ∀ i, Q i ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ r ∣ m ∧ ∃ x : Fin d → k,
      (∀ j, x j ^ (p ^ (2*m)) = x j) ∧
      ∀ i : ℕ, 0 < i → i ≤ m →
        eval (fun j => x j ^ (p ^ i) - x j) (Q ⟨i % r, Nat.mod_lt _ hr⟩) ≠ 0 := by
  let B := Finset.univ.sup fun i => (Q i).totalDegree
  let T (i : ℕ) := Q ⟨(i+1) % r, Nat.mod_lt _ hr⟩
  let P (i : ℕ) := shear (p ^ (i+1)) (T i)
  have hp := (Fact.out : p.Prime).one_lt
  have hn : ∀ i, P i ≠ 0 := fun i =>
    shear_ne_zero _ (one_lt_pow₀ hp (Nat.succ_ne_zero i)) _ (hne _)
  have hd : ∀ i, (P i).totalDegree ≤ B * (1 + p ^ (i+1)) := by
    intro i
    refine le_trans (substitution_bound (T i) _ (1 + p ^ (i+1)) ?_)
      (Nat.mul_le_mul_right _ (Finset.le_sup (f := fun j => (Q j).totalDegree)
        (Finset.mem_univ _)))
    intro j
    apply (totalDegree_sub _ _).trans
    rw [totalDegree_X_pow, totalDegree_X]
    omega
  obtain ⟨m,hm,hrm,x,hx,_,ha⟩ := extension_avoidance p r B hr 1 P one_ne_zero
    (by simp) hn hd
  refine ⟨m,hm,hrm,x,hx,?_⟩
  rintro (_|i) hi him
  · omega
  · simpa only [P, T, eval_shear] using ha i (by omega)

theorem disjoint_orbit {α : Type*} (F : α ≃ α) (T : Set α) (m : ℕ)
    (hperiod : (F^[2*m]) '' T = T)
    (half : ∀ i : ℕ, 0 < i → i ≤ m → Disjoint T ((F^[i]) '' T)) :
    Pairwise (fun i j : Fin (2*m) => Disjoint ((F^[i.val]) '' T) ((F^[j.val]) '' T)) := by
  have h : ∀ a b : ℕ, a < b → b < 2*m → Disjoint ((F^[a]) '' T) ((F^[b]) '' T) := by
    intro a b hab hb
    have strip (u v : ℕ) (hu : 0 < v) (hv : v ≤ m) :
        Disjoint ((F^[u]) '' T) ((F^[u+v]) '' T) := by
      rw [Function.iterate_add, Set.image_comp]
      exact Set.disjoint_image_of_injective (F.injective.iterate u) (half v hu hv)
    by_cases hsmall : b - a ≤ m
    · simpa only [Nat.add_sub_of_le hab.le] using strip a (b-a) (by omega) hsmall
    · have h' := strip b (a+2*m-b) (by omega) (by omega)
      rw [Nat.add_sub_of_le (by omega : b ≤ a+2*m), Function.iterate_add,
        Set.image_comp, hperiod] at h'
      exact h'.symm
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact h _ _ hlt j.isLt
  · exact (h _ _ hlt i.isLt).symm

#print axioms avoid_shear_differences
#print axioms disjoint_orbit
end HartshorneC.OddGrid
