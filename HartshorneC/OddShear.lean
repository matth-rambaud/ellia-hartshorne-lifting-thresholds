module

public import HartshorneC.OddConjugateField
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Additive shears and their Frobenius differences. -/
@[expose] public noncomputable section
open MvPolynomial Finset
namespace HartshorneC.OddGrid

variable {k : Type} [Field k] {d : ℕ}

theorem substitution_bound (P : MvPolynomial (Fin d) k)
    (f : Fin d → MvPolynomial (Fin d) k) (B : ℕ) (hf : ∀ i, (f i).totalDegree ≤ B) :
    (aeval f P).totalDegree ≤ P.totalDegree * B := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro s hs
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (Nat.mul_le_mul_right B (le_totalDegree hs))
  rw [Finsupp.sum, sum_mul]
  exact sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))

theorem difference_surjective [IsAlgClosed k] (n : ℕ) (hn : 1 < n) (b : k) :
    ∃ a : k, a ^ n - a = b := by
  open Polynomial in
    have h : (Polynomial.X ^ n - Polynomial.X - Polynomial.C b).degree ≠ 0 := by
      rw [degree_sub_eq_left_of_degree_lt]
      · rw [degree_X_pow_sub_X hn]; exact_mod_cast (by omega : n ≠ 0)
      · rw [degree_X_pow_sub_X hn]
        exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ h
    exact ⟨a, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using ha)⟩

def shear (n : ℕ) (P : MvPolynomial (Fin d) k) :=
  aeval (fun i : Fin d => (X i : MvPolynomial (Fin d) k) ^ n - X i) P

theorem eval_shear (n : ℕ) (P : MvPolynomial (Fin d) k) (x : Fin d → k) :
    eval x (shear n P) = eval (fun i => x i ^ n - x i) P := by
  apply DFunLike.congr_fun (f := (eval x).comp
    (aeval (fun i : Fin d => (X i : MvPolynomial (Fin d) k) ^ n - X i)).toRingHom)
  ext <;> simp

theorem shear_ne_zero [IsAlgClosed k] (n : ℕ) (hn : 1 < n)
    (P : MvPolynomial (Fin d) k) (hP : P ≠ 0) : shear n P ≠ 0 := by
  intro h
  apply hP
  apply MvPolynomial.funext
  intro y
  choose x hx using fun i => difference_surjective n hn (y i)
  simpa [h, hx] using (eval_shear n P x).symm

#print axioms shear_ne_zero
end HartshorneC.OddGrid
