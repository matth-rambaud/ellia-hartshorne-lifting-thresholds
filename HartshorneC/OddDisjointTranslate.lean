module

public import HartshorneC.OddShearOrbit

/-! Disjoint Frobenius translates by an additive group of projective shears. -/
public section
open MvPolynomial
namespace HartshorneC.OddGrid

variable {k α : Type} [Field k] [IsAlgClosed k] {d : ℕ}

theorem disjoint_translate (p r : ℕ) [Fact p.Prime] [CharP k p] (hr : 0 < r)
    (F : α ≃ α) (T : Set α) (hper : F^[r] '' T = T)
    (a : (Fin d → k) → α ≃ α)
    (hsub : ∀ x y z, (a x).symm (a y z) = a (y - x) z)
    (hF : ∀ x z, F (a x z) = a (fun i => x i ^ p) (F z))
    (hbad : ∀ i : Fin r, ∃ Q : MvPolynomial (Fin d) k, Q ≠ 0 ∧
      ∀ x, ¬ Disjoint T (a x '' (F^[i.val] '' T)) → eval x Q = 0) :
    ∃ (m : ℕ) (x : Fin d → k), 0 < m ∧ r ∣ m ∧ (∀ j, x j ^ (p ^ (2*m)) = x j) ∧
      Pairwise (fun i j : Fin (2*m) =>
        Disjoint (F^[i.val] '' (a x '' T)) (F^[j.val] '' (a x '' T))) := by
  choose Q hQ using hbad
  obtain ⟨m, hm, hrm, x, hx, hg⟩ :=
    avoid_shear_differences p r hr Q (fun i => (hQ i).1)
  have periodic (n : ℕ) : F^[r*n] '' T = T := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, Function.iterate_add, Set.image_comp, hper, ih]
  have translate (n : ℕ) : F^[n] '' (a x '' T) =
      a (fun j => x j ^ (p ^ n)) '' (F^[n] '' T) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext t
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hF, Function.iterate_succ_apply', pow_succ]
      simp only [pow_mul]
  refine ⟨m, x, hm, hrm, hx, disjoint_orbit F _ _ ?_ ?_⟩
  · obtain ⟨n, hn⟩ := dvd_mul_of_dvd_right hrm 2
    rw [translate, show (fun j => x j ^ (p ^ (2*m))) = x from funext hx, hn, periodic]
  intro i hi him
  have he : F^[i] '' T = F^[i % r] '' T := by
    conv_lhs => rw [← Nat.mod_add_div i r, Function.iterate_add, Set.image_comp, periodic]
  rw [translate, he]
  have hdis : Disjoint T (a ((fun j => x j ^ (p ^ i)) - x) '' (F^[i % r] '' T)) :=
    Classical.byContradiction fun hn => hg i hi him ((hQ ⟨i % r, Nat.mod_lt _ hr⟩).2 _ hn)
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
  apply Set.disjoint_left.mp hdis hu
  exact ⟨v, hv, by rw [← hsub, heq, Equiv.symm_apply_apply]⟩

#print axioms disjoint_translate
end HartshorneC.OddGrid
