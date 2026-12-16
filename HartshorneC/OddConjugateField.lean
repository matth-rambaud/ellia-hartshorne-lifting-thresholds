module

public import HartshorneC.OddConjugateGrid
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Avoidance over extensions of a prescribed field of definition. -/
public section
open MvPolynomial Finset
namespace HartshorneC.OddGrid

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}

theorem finite_field_grid (p N : ℕ) [Fact p.Prime] [CharP k p] (hN : N ≠ 0) :
    ∃ S : Finset k, S.card = p ^ N ∧ ∀ x ∈ S, x ^ (p ^ N) = x := by
  classical
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  let K := GaloisField p N
  let : Fintype K := Fintype.ofFinite _
  let e : K →ₐ[ZMod p] k := IsAlgClosed.lift
  have hc : Fintype.card K = p ^ N := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p N hN]
  refine ⟨univ.image e, by rw [card_image_of_injective _ (show Function.Injective (⇑e) from e.injective), card_univ, hc], ?_⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_image.mp hx
  rw [← map_pow, ← hc, FiniteField.pow_card]

theorem extension_avoidance (p r B : ℕ) [Fact p.Prime] [CharP k p] (hr : 0 < r)
    (D : MvPolynomial (Fin d) k) (P : ℕ → MvPolynomial (Fin d) k)
    (hD : D ≠ 0) (hd : D.totalDegree ≤ B)
    (hne : ∀ i, P i ≠ 0)
    (hdeg : ∀ i, (P i).totalDegree ≤ B * (1 + p ^ (i+1))) :
    ∃ m : ℕ, 0 < m ∧ r ∣ m ∧ ∃ x : Fin d → k,
      (∀ j, x j ^ (p ^ (2*m)) = x j) ∧ eval x D ≠ 0 ∧ ∀ i < m, eval x (P i) ≠ 0 := by
  let m := r * (5 * B + 1)
  have hp := (Fact.out : p.Prime).two_le
  have hm : 5 * B + 1 ≤ m := Nat.le_mul_of_pos_left _ hr
  obtain ⟨S,hS,hfix⟩ := finite_field_grid (k := k) p (2*m) (by omega)
  obtain ⟨x,hx,hxD,hxP⟩ := simultaneous_avoidance p m B hp
    (lt_trans (by omega : 5 * B < m) (Nat.lt_pow_self hp)) S hS D P hD hd
    (fun i _ => hne i) (fun i _ => hdeg i)
  exact ⟨m, by omega, dvd_mul_right _ _, x, fun j => hfix _ (hx j), hxD, hxP⟩

#print axioms extension_avoidance
end HartshorneC.OddGrid
