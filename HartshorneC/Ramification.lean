module

public import HartshorneC.BaseChange
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Reduction from arbitrary ramification to a finite order lifting problem. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsDiscreteValuationRing

namespace HartshorneC

variable {R : Type} [CommRing R] {K : Type} [Field K]

/-- The order-n infinitesimal neighbourhood, with order 1 the residue field. -/
abbrev Trunc (π : R) (n : ℕ) := R ⧸ Ideal.span ({π ^ n} : Set R)

def truncMap (π : R) (n : ℕ) : R →+* Trunc π n :=
  Ideal.Quotient.mk _

def truncRed (red : R →+* K) {π : R} (hπ : red π = 0) {n : ℕ} (hn : 0 < n) :
    Trunc π n →+* K :=
  Ideal.Quotient.lift _ red (by
    suffices Ideal.span ({π ^ n} : Set R) ≤ RingHom.ker red from
      fun _ hx => RingHom.mem_ker.mp (this hx)
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, hπ, zero_pow hn.ne'])

@[simp]
theorem truncRed_map (red : R →+* K) {π : R} (hπ : red π = 0) {n : ℕ}
    (hn : 0 < n) (x : R) : truncRed red hπ hn (truncMap π n x) = red x :=
  Ideal.Quotient.lift_mk _ _ _

theorem truncRed_surjective {red : R →+* K} (hred : Function.Surjective red)
    {π : R} (hπ : red π = 0) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (truncRed red hπ hn) := by
  intro y
  obtain ⟨x, rfl⟩ := hred y
  exact ⟨truncMap π n x, truncRed_map red hπ hn x⟩

theorem HasFlatEmbeddedLift.truncate {C : Scheme} {i : C ⟶ P3 (.of K)}
    {red : R →+* K} (h : HasFlatEmbeddedLift i (CommRingCat.ofHom red))
    {π : R} (hπ : red π = 0) {n : ℕ} (hn : 0 < n) :
    HasFlatEmbeddedLift i (CommRingCat.ofHom (truncRed red hπ hn)) := by
  apply h.restrict (CommRingCat.ofHom (truncMap π n))
  rw [← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom (RingHom.ext fun x => truncRed_map red hπ hn x)

section DVR

variable [IsDomain R]

/-- The exact cutoff. In particular p survives modulo π^(e+1). -/
theorem trunc_char_iff {π : R} (hi : Irreducible π) {p e : ℕ}
    (he : Associated (p : R) (π ^ e)) (n : ℕ) :
    (p : Trunc π n) = 0 ↔ n ≤ e := by
  rw [← map_natCast (truncMap π n) p]
  change Ideal.Quotient.mk _ (p : R) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro h
    exact (pow_dvd_pow_iff hi.ne_zero hi.not_isUnit).mp (h.trans he.dvd)
  · intro h
    exact (pow_dvd_pow π h).trans he.symm.dvd

theorem ramification_index [IsDiscreteValuationRing R] [CharZero R] (red : R →+* K)
    {p : ℕ} (hp : p.Prime) (hpK : (p : K) = 0) :
    ∃ (π : R) (e : ℕ), Irreducible π ∧ 0 < e ∧ red π = 0 ∧
      Associated (p : R) (π ^ e) := by
  obtain ⟨π, hi⟩ := exists_irreducible R
  obtain ⟨e, he⟩ := associated_pow_irreducible
    (Nat.cast_ne_zero.mpr hp.ne_zero : (p : R) ≠ 0) hi
  have hz : red π ^ e = 0 := by
    obtain ⟨u, hu⟩ := he
    rw [← map_pow, ← hu, map_mul, map_natCast, hpK, zero_mul]
  have hpos : e ≠ 0 := by
    rintro rfl
    simp at hz
  exact ⟨π, e, hi, Nat.pos_of_ne_zero hpos, eq_zero_of_pow_eq_zero hz, he⟩

end DVR

/-- A sufficient finite order criterion on a specified curve. For every
putative ramification index e, it suffices to derive p = 0 at order e+1
from a family of order 2e+1. -/
theorem noCharZeroLift_of_finite_order {k : Type} [Field k] {C : Scheme}
    {i : C ⟶ P3 (.of k)} {p : ℕ} [CharP k p] (hp : p.Prime)
    (obstruction : ∀ (K : Type) [Field K] (f : k →+* K)
      (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
      (red : R →+* K), Function.Surjective red →
      ∀ (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ (hπ : red π = 0),
      HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
        (CommRingCat.ofHom (truncRed red hπ (Nat.succ_pos (2 * e)))) →
      (p : Trunc π (e + 1)) = 0) :
    NoCharZeroLift i := by
  intro K _ f R _ _ _ _ red hs h
  have hpK : (p : K) = 0 := by
    rw [← map_natCast f p, CharP.cast_eq_zero k p, map_zero]
  obtain ⟨π, e, hi, he, hπ, hpe⟩ := ramification_index red hp hpK
  have hz := obstruction K f R red hs π e hi he hπ (h.truncate hπ (Nat.succ_pos _))
  exact Nat.not_succ_le_self e ((trunc_char_iff hi hpe (e + 1)).mp hz)

end HartshorneC
