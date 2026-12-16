module

public import HartshorneC.IncidencePrimeSurfaceGeometric
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Polynomial

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial

section CutIdeals

variable {R : Type} [CommRing R]

/-- The ideal cut out by the coordinates with index less than \(i\). -/
def primeCutIdeal (F : Fin 4 → R) (i : ℕ) : Ideal R :=
  Ideal.span (F '' {j | (j : ℕ) < i})

theorem primeCutIdeal_le_iff (F : Fin 4 → R) (i : ℕ) (P : Ideal R) :
    primeCutIdeal F i ≤ P ↔ ∀ j : Fin 4, (j : ℕ) < i → F j ∈ P := by
  rw [primeCutIdeal, Ideal.span_le, Set.image_subset_iff]
  rfl

/-- If each relevant minimal prime of the old cut misses the next equation,
every relevant prime of the refined cut has height at least one greater
than the old lower bound. -/
theorem primeCutIdeal_height_succ (F G : Fin 4 → R) (i : Fin 4)
    (relevant : Ideal R → Prop) (hmono : ∀ {P Q}, Q ≤ P → relevant P → relevant Q)
    (b : ℕ)
    (hprev : ∀ P : Ideal R, P.IsPrime → relevant P → primeCutIdeal F i ≤ P →
      (b : ℕ∞) ≤ P.height)
    (hretain : ∀ P : Ideal R, P.IsPrime → primeCutIdeal G i ≤ P → primeCutIdeal F i ≤ P)
    (hcut : ∀ Q ∈ (primeCutIdeal F i).minimalPrimes, relevant Q → G i ∉ Q)
    (P : Ideal R) (hp : P.IsPrime) (hP : relevant P)
    (hnew : primeCutIdeal G ((i : ℕ) + 1) ≤ P) :
    ((b + 1 : ℕ) : ℕ∞) ≤ P.height := by
  have : P.IsPrime := hp
  have hg (j : Fin 4) (hj : (j : ℕ) < (i : ℕ) + 1) : G j ∈ P :=
    (primeCutIdeal_le_iff G _ P).mp hnew j hj
  have hOld := hretain P hp ((primeCutIdeal_le_iff G _ P).mpr
    (fun j hj => hg j (Nat.lt_succ_of_lt hj)))
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hOld
  have hrelQ := hmono hQP hP
  have : Q.IsPrime := hQ.isPrime
  have hlt : Q < P := lt_of_le_of_ne hQP (fun he => hcut Q hQ hrelQ
    (he ▸ hg i (Nat.lt_succ_self _)))
  rw [Nat.cast_add, Nat.cast_one]
  exact (add_le_add (hprev Q hQ.isPrime hrelQ hQ.le) (le_refl 1)).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

end CutIdeals

section GeometricWitnesses

variable {K : Type} [Field K] [IsAlgClosed K] {m : ℕ}

theorem exists_primeWitness_not_vanishing (Q : Ideal (MvPolynomial (Fin m) K))
    (hQ : Q.IsPrime) (f : MvPolynomial (Fin m) K) (hf : f ∉ Q) :
    ∃ x : Fin m → K, Q ≤ RingHom.ker (eval x) ∧ eval x f ≠ 0 := by
  by_contra! h
  have he : f ∈ vanishingIdeal K (zeroLocus K Q) := by
    intro x hx
    change eval x f = 0
    apply h x
    intro g hg
    exact hx g hg
  rw [vanishingIdeal_zeroLocus_eq_radical, hQ.radical] at he
  exact hf he

/-- Finitely many evaluation points suffice to test minimal primes that
avoid a fixed finite collection of closed sets. -/
theorem exists_primeCutWitnesses {α : Type}
    (I : Ideal (MvPolynomial (Fin m) K)) (missed : Finset α)
    (J : α → Ideal (MvPolynomial (Fin m) K)) :
    ∃ T : Finset (Fin m → K),
      (∀ x ∈ T, ∀ a ∈ missed, ¬ J a ≤ RingHom.ker (eval x)) ∧
      ∀ Q ∈ I.minimalPrimes, (∀ a ∈ missed, ¬ J a ≤ Q) →
        ∃ x ∈ T, Q ≤ RingHom.ker (eval x) := by
  classical
  let S := {Q | Q ∈ I.minimalPrimes ∧ ∀ a ∈ missed, ¬ J a ≤ Q}
  have hS : S.Finite := I.finite_minimalPrimes_of_isNoetherianRing.subset
    (fun _ h => h.1)
  let _ : Fintype S := hS.fintype
  have hpoint (Q : S) : ∃ x : Fin m → K, Q.val ≤ RingHom.ker (eval x) ∧
      ∀ a ∈ missed, ¬ J a ≤ RingHom.ker (eval x) := by
    have hex (a) : ∃ g : MvPolynomial (Fin m) K, a ∈ missed → g ∈ J a ∧ g ∉ Q.val := by
      by_cases ha : a ∈ missed
      · obtain ⟨g, hg, hgn⟩ := Set.not_subset.mp (Q.property.2 a ha)
        exact ⟨g, fun _ => ⟨hg, hgn⟩⟩
      · exact ⟨0, fun h => (ha h).elim⟩
    choose g hg using hex
    have hp : Q.val.IsPrime := Q.property.1.isPrime
    have hn : (∏ a ∈ missed, g a) ∉ Q.val := by
      intro hm
      have he := (Ideal.Quotient.eq_zero_iff_mem (I := Q.val)).mpr hm
      rw [map_prod] at he
      exact (Finset.prod_ne_zero_iff.mpr fun a ha =>
        fun hz => (hg a ha).2 ((Ideal.Quotient.eq_zero_iff_mem (I := Q.val)).mp hz)) he
    obtain ⟨x, hx, hxn⟩ := exists_primeWitness_not_vanishing Q.val hp _ hn
    refine ⟨x, hx, fun a ha hle => hxn ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero ha (hle (hg a ha).1)
  choose x hx using hpoint
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · intro y hy
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hx Q).2
  · intro Q hQ hmiss
    let q : S := ⟨Q, hQ, hmiss⟩
    exact ⟨x q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, (hx q).1⟩

omit [IsAlgClosed K] in
theorem primeCut_height_le_vars (P : Ideal (MvPolynomial (Fin m) K)) (hP : P.IsPrime) :
    P.height ≤ (m : ℕ∞) := by
  have hd := Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top
  apply WithBot.coe_le_coe.mp
  simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field] using hd

end GeometricWitnesses

end HartshorneC
