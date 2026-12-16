module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace HartshorneC

/-!  The affine part of the incidence obstruction.  A lifted copy of the
rows, verticals, and diagonals of the prime subplane gives the cyclic
successor equations below.  This lemma isolates the ring-theoretic end of
that argument; it does not assume that the ring has characteristic p. -/

theorem char_determined_by_cyclic_successor {R : Type*} [Ring R]
    (p : ℕ) (c : ℕ → R)
    (step : ∀ i, c (i + 1) = c i + 1)
    (cycle : c p = c 0) : (p : R) = 0 := by
  have h : ∀ n, c n = c 0 + (n : R) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [step n, ih]
        simp [Nat.cast_succ, add_assoc]
  have hp := h p
  rw [cycle] at hp
  have := congrArg (fun x : R => x - c 0) hp
  simpa using this.symm

theorem char_determined_by_unit_cyclic_step {R : Type*} [CommRing R]
    (p : ℕ) (c : ℕ → R) (a : R) (ha : IsUnit a)
    (step : ∀ i, c (i + 1) = c i + a) (cycle : c p = c 0) :
    (p : R) = 0 := by
  obtain ⟨u, hu⟩ := ha
  let d : ℕ → R := fun i => c i * (↑u⁻¹)
  have ds : ∀ i, d (i + 1) = d i + 1 := by
    intro i
    dsimp [d]
    rw [step i]
    calc
      (c i + a) * (↑u⁻¹) = c i * (↑u⁻¹) + (u : R) * (↑u⁻¹) := by rw [← hu]; ring
      _ = c i * (↑u⁻¹) + 1 := by simp
  have dc : d p = d 0 := by simp [d, cycle]
  exact char_determined_by_cyclic_successor p d ds dc

end HartshorneC
