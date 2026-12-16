module

public import HartshorneC.DivisorWittFlat
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.FieldTheory.Perfect

@[expose] public noncomputable section

namespace HartshorneC.WittCurve

variable (k : Type*) [CommRing k]

/-- The residue homomorphism of the length-two Witt ring. -/
def wittTwoReduction : TruncatedWittVector 2 2 k →+* k where
  toFun := TruncatedWittVector.coeff 0
  map_zero' := by simp
  map_one' := by
    rw [← map_one (WittVector.truncate (p := 2) (R := k) 2), WittVector.coeff_truncate]
    exact WittVector.one_coeff_zero 2 k
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective 2 2 k x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective 2 2 k y
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact map_mul (WittVector.constantCoeff (p := 2) (R := k)) x y
  map_add' x y := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective 2 2 k x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective 2 2 k y
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact map_add (WittVector.constantCoeff (p := 2) (R := k)) x y

theorem wittTwoReduction_surjective : Function.Surjective (wittTwoReduction k) := by
  intro x
  exact ⟨TruncatedWittVector.mk 2 (fun _ => x), rfl⟩

variable [CharP k 2]

private theorem coeff_zero_two_mul (x : TruncatedWittVector 2 2 k) :
    TruncatedWittVector.coeff 0 (2 * x) = 0 := by
  let trunc := WittVector.truncate (p := 2) (R := k) 2
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective 2 2 k x
  have htwo : trunc 2 = 2 := map_natCast trunc 2
  change TruncatedWittVector.coeff 0 (2 * trunc y) = 0
  rw [← htwo, ← map_mul, mul_comm]
  exact WittVector.mul_charP_coeff_zero y

private theorem coeff_one_two_mul (x : TruncatedWittVector 2 2 k) :
    TruncatedWittVector.coeff 1 (2 * x) = (TruncatedWittVector.coeff 0 x) ^ 2 := by
  let trunc := WittVector.truncate (p := 2) (R := k) 2
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective 2 2 k x
  have htwo : trunc 2 = 2 := map_natCast trunc 2
  change TruncatedWittVector.coeff 1 (2 * trunc y) = (TruncatedWittVector.coeff 0 (trunc y)) ^ 2
  rw [← htwo, ← map_mul, mul_comm]
  exact WittVector.mul_charP_coeff_succ y 0

variable [PerfectRing k 2]

/-- Exact reduction by two in the actual Witt ring, from the two
coefficients of multiplication by the prime and perfection of the field. -/
theorem exact_reduction_truncated_witt : ExactReductionByTwo (wittTwoReduction k) := by
  refine ⟨?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨r, hr⟩ := (PerfectRing.bijective_frobenius (R := k) (p := 2)).surjective
        (TruncatedWittVector.coeff 1 x)
      let y : TruncatedWittVector 2 2 k := TruncatedWittVector.mk 2 (fun _ => r)
      refine ⟨y, TruncatedWittVector.ext ?_⟩
      intro i
      fin_cases i
      · change TruncatedWittVector.coeff 0 x = TruncatedWittVector.coeff 0 (2 * y)
        rw [coeff_zero_two_mul]
        exact hx
      · change TruncatedWittVector.coeff 1 x = TruncatedWittVector.coeff 1 (2 * y)
        rw [coeff_one_two_mul]
        exact hr.symm
    · rintro ⟨y, rfl⟩
      exact coeff_zero_two_mul k y
  · intro x y
    change (2 : TruncatedWittVector 2 2 k) * x = 2 * y ↔
      TruncatedWittVector.coeff 0 x = TruncatedWittVector.coeff 0 y
    constructor
    · intro h
      have hh := congrArg (TruncatedWittVector.coeff 1) h
      rw [coeff_one_two_mul, coeff_one_two_mul] at hh
      exact (PerfectRing.bijective_frobenius (R := k) (p := 2)).injective hh
    · intro h
      apply TruncatedWittVector.ext
      intro i
      fin_cases i
      · change TruncatedWittVector.coeff 0 (2 * x) = TruncatedWittVector.coeff 0 (2 * y)
        rw [coeff_zero_two_mul, coeff_zero_two_mul]
      · change TruncatedWittVector.coeff 1 (2 * x) = TruncatedWittVector.coeff 1 (2 * y)
        rw [coeff_one_two_mul, coeff_one_two_mul, h]

/-- The multiplication-by-two complex in the actual length-two Witt ring is
exact, so flat local Witt algebras inherit it. -/
theorem exact_double_truncated_witt : Function.Exact
    (LinearMap.lsmul (TruncatedWittVector 2 2 k) (TruncatedWittVector 2 2 k) 2)
    (LinearMap.lsmul (TruncatedWittVector 2 2 k) (TruncatedWittVector 2 2 k) 2) := by
  intro x
  change (2 : TruncatedWittVector 2 2 k) * x = 0 ↔ ∃ y : TruncatedWittVector 2 2 k, 2 * y = x
  have h := (exact_reduction_truncated_witt k).double_eq_iff x 0
  rw [mul_zero, map_zero] at h
  rw [h, (exact_reduction_truncated_witt k).kernel_eq_doubles]
  exact exists_congr fun _ => eq_comm

#print axioms exact_reduction_truncated_witt
#print axioms exact_double_truncated_witt

end HartshorneC.WittCurve
