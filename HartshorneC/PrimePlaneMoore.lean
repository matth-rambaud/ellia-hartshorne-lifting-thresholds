module

public import HartshorneC.PrimePlaneArrangement
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Trace coordinates and the invertible projective change of chart over the cubic field. -/

@[expose] public noncomputable section

open scoped Matrix

namespace HartshorneC.PrimePlane

variable {p : ℕ} [hp : Fact p.Prime]

/-- Choose a prime-field basis of the cubic field. -/
def cubicBasis : Module.Basis (Fin 3) (ZMod p) (CubicField p) :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p (by decide))

theorem algebraMap_trace_eq (z : CubicField p) :
    algebraMap (ZMod p) (CubicField p) (Algebra.trace (ZMod p) (CubicField p) z) =
      z ^ p + z ^ (p ^ 2) + z := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_eq_fintype_card, ZMod.card,
    GaloisField.finrank p (n := 3) (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

theorem algebraMap_norm_eq (z : CubicField p) :
    algebraMap (ZMod p) (CubicField p) (Algebra.norm (ZMod p) z) = z ^ normExponent p := by
  rw [FiniteField.algebraMap_norm_eq_pow_sum, Nat.card_eq_fintype_card, ZMod.card,
    GaloisField.finrank p (n := 3) (by decide)]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    normExponent]
  ring

theorem norm_eq_one_iff (z : CubicField p) :
    Algebra.norm (ZMod p) z = 1 ↔ z ^ normExponent p = 1 := by
  rw [← algebraMap_norm_eq, ← map_one (algebraMap (ZMod p) (CubicField p))]
  exact (algebraMap (ZMod p) (CubicField p)).injective.eq_iff.symm

theorem sub_one_mul_normExponent : (p - 1) * normExponent p = p ^ 3 - 1 := by
  have h : (p - 1) * normExponent p + 1 = p ^ 3 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    rw [hn, Nat.succ_sub_one, normExponent, Nat.succ_eq_add_one]
    ring
  omega

/-- The projective point of a nonzero cubic-field element, in norm-one coordinates. -/
def coordinate (z : CubicField p) (hz : z ≠ 0) : NormOne p (CubicField p) := by
  letI : Fintype (CubicField p) := Fintype.ofFinite _
  have hcard : Fintype.card (CubicField p) = p ^ 3 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 3 (by decide)]
  refine ⟨z ^ (p - 1), ?_⟩
  rw [← pow_mul, sub_one_mul_normExponent, ← hcard]
  exact FiniteField.pow_card_sub_one_eq_one z hz

theorem mul_coordinate (z : CubicField p) (hz : z ≠ 0) :
    z * (coordinate z hz : CubicField p) = z ^ p := by
  change z * z ^ (p - 1) = z ^ p
  rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]

theorem mul_endpoint_coordinate (z : CubicField p) (hz : z ≠ 0) :
    z * endpoint (coordinate z hz) = z ^ (p ^ 2) := by
  have h : (p - 1) * (p + 1) + 1 = p ^ 2 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    rw [hn, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  change z * (z ^ (p - 1)) ^ (p + 1) = z ^ (p ^ 2)
  rw [← pow_mul, ← pow_succ', h]

/-- The trace incidence becomes the crossing equation after dividing by `wz`. -/
theorem trace_incident_iff {w z : CubicField p} (hw : w ≠ 0) (hz : z ≠ 0) :
    Algebra.trace (ZMod p) (CubicField p) (w * z) = 0 ↔
      edge (some (coordinate z hz)) (.inr (coordinate w hw)) := by
  have h :
      algebraMap (ZMod p) (CubicField p) (Algebra.trace (ZMod p) (CubicField p) (w * z)) =
      (w * z) * (1 + (coordinate w hw : CubicField p) * coordinate z hz +
        endpoint (coordinate w hw) * endpoint (coordinate z hz)) := by
    rw [algebraMap_trace_eq, mul_pow, mul_pow, ← mul_coordinate w hw, ← mul_coordinate z hz,
      ← mul_endpoint_coordinate w hw, ← mul_endpoint_coordinate z hz]
    ring
  change _ ↔ 1 + (coordinate w hw : CubicField p) * coordinate z hz +
    endpoint (coordinate w hw) * endpoint (coordinate z hz) = 0
  rw [← map_eq_zero_iff (algebraMap (ZMod p) (CubicField p))
    (algebraMap (ZMod p) (CubicField p)).injective, h]
  exact ⟨fun hzero => (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hw hz),
    fun hzero => by rw [hzero, mul_zero]⟩

/-- These coordinates cyclically permute the usual Moore column
`[z, z^p, z^(p^2)]` so the homogenizing coordinate is last. -/
def frobeniusVector (z : CubicField p) : Fin 3 → CubicField p :=
  fun i => z ^ (p ^ (![1, 2, 0] : Fin 3 → ℕ) i)

theorem frobeniusVector_coordinate (z : CubicField p) (hz : z ≠ 0) :
    frobeniusVector z = z • ![(coordinate z hz : CubicField p), endpoint (coordinate z hz), 1] := by
  funext i
  fin_cases i
  · simpa [frobeniusVector, Pi.smul_apply, smul_eq_mul] using (mul_coordinate z hz).symm
  · simpa [frobeniusVector, Pi.smul_apply, smul_eq_mul] using (mul_endpoint_coordinate z hz).symm
  · simp [frobeniusVector]

/-- The columns of the Moore matrix are the Frobenius vectors of the basis elements. -/
def moore (b : Module.Basis (Fin 3) (ZMod p) (CubicField p)) :
    Matrix (Fin 3) (Fin 3) (CubicField p) :=
  fun i j => frobeniusVector (b j) i

theorem frobeniusVector_dot (w z : CubicField p) :
    frobeniusVector w ⬝ᵥ frobeniusVector z =
      algebraMap (ZMod p) (CubicField p) (Algebra.trace (ZMod p) (CubicField p) (w * z)) := by
  rw [algebraMap_trace_eq, mul_pow, mul_pow]
  simp [dotProduct, Fin.sum_univ_three, frobeniusVector]

/-- The Moore matrix of a trace-dual basis, transposed, is a left inverse. -/
theorem transpose_traceDual_mul_moore (b : Module.Basis (Fin 3) (ZMod p) (CubicField p)) :
    (moore b.traceDual).transpose * moore b = 1 := by
  ext i j
  change frobeniusVector (b.traceDual i) ⬝ᵥ frobeniusVector (b j) = _
  rw [frobeniusVector_dot, b.trace_traceDual_mul, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Invertibility of the Moore matrix, proved with the trace-dual basis. -/
theorem moore_det_unit (b : Module.Basis (Fin 3) (ZMod p) (CubicField p)) :
    IsUnit (moore b).det := by
  have hm := congrArg Matrix.det (transpose_traceDual_mul_moore b)
  rw [Matrix.det_mul, Matrix.det_one] at hm
  exact isUnit_of_mul_isUnit_right (hm ▸ isUnit_one)

/-- A vector over the prime field represents an element via the chosen basis. -/
def basisElement (b : Module.Basis (Fin 3) (ZMod p) (CubicField p))
    (v : Fin 3 → ZMod p) : CubicField p := b.equivFun.symm v

theorem basisElement_ne_zero (b : Module.Basis (Fin 3) (ZMod p) (CubicField p))
    {v : Fin 3 → ZMod p} (hv : v ≠ 0) : basisElement b v ≠ 0 := by
  intro hz
  apply hv
  apply b.equivFun.symm.injective
  simpa [basisElement] using hz

private theorem basisElement_frobenius (b : Module.Basis (Fin 3) (ZMod p) (CubicField p))
    (v : Fin 3 → ZMod p) (n : ℕ) :
    basisElement b v ^ (p ^ n) =
      ∑ j : Fin 3, algebraMap (ZMod p) (CubicField p) (v j) * (b j ^ (p ^ n)) := by
  let f := FiniteField.frobeniusAlgHom (ZMod p) (CubicField p) ^ n
  have hf (x : CubicField p) : f x = x ^ (p ^ n) := by
    simp only [f, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  simp_rw [← hf]
  rw [basisElement, b.equivFun_symm_apply, map_sum]
  simp [Algebra.smul_def]

/-- The projective change of point coordinates induced by the Moore matrix. -/
theorem moore_mulVec (b : Module.Basis (Fin 3) (ZMod p) (CubicField p))
    (v : Fin 3 → ZMod p) :
    moore b *ᵥ (algebraMap (ZMod p) (CubicField p) ∘ v) =
      frobeniusVector (basisElement b v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, moore, frobeniusVector, Function.comp_apply,
    basisElement_frobenius]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A covector with coordinates `v` changes to the Frobenius vector of the
element represented by `v` in the trace-dual basis. -/
theorem traceDual_vecMul_moore (b : Module.Basis (Fin 3) (ZMod p) (CubicField p))
    (v : Fin 3 → ZMod p) :
    frobeniusVector (basisElement b.traceDual v) ᵥ* moore b =
      algebraMap (ZMod p) (CubicField p) ∘ v := by
  funext j
  change frobeniusVector (basisElement b.traceDual v) ⬝ᵥ frobeniusVector (b j) = _
  rw [frobeniusVector_dot]
  have he := congrFun (b.traceDual.equivFun.apply_symm_apply v) j
  change b.traceDual.repr (basisElement b.traceDual v) j = v j at he
  rw [b.traceDual_repr_apply, Algebra.traceForm_apply] at he
  exact congrArg (algebraMap (ZMod p) (CubicField p)) he

#print axioms norm_eq_one_iff
#print axioms trace_incident_iff
#print axioms moore_det_unit
#print axioms moore_mulVec
#print axioms traceDual_vecMul_moore

end HartshorneC.PrimePlane
