module

public import HartshorneC.FiniteOrder
public import Mathlib.NumberTheory.Padics.RingHoms

/-! Consequences of the finite-order obstruction for prime-field curves. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Padic

namespace HartshorneC

/-- A lift over `ZMod n` can be based over any ring in which `n` vanishes.
The residue square commutes by uniqueness of ring homomorphisms from `ZMod n`. -/
private theorem HasFlatEmbeddedLift.zmod_baseChange
    {p n : ℕ} {C : Scheme} {i : C ⟶ P3 (.of (ZMod p))}
    {red : ZMod n →+* ZMod p}
    (h : HasFlatEmbeddedLift i (CommRingCat.ofHom red))
    {A K : Type} [CommRing A] [CommRing K] (f : ZMod p →+* K) (s : A →+* K)
    (hn : (n : A) = 0) :
    HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom s) := by
  let j : ZMod n →+* A := ZMod.castHom (ringChar.dvd hn) A
  have hcomm : CommRingCat.ofHom red ≫ CommRingCat.ofHom f =
      CommRingCat.ofHom j ≫ CommRingCat.ofHom s := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom (Subsingleton.elim _ _)
  obtain ⟨X, J, u, hJ, hflat, hcart⟩ := h
  have hbig := (IsPullback.of_hasPullback i (ambientMap (CommRingCat.ofHom f))).paste_horiz hcart
  rw [← ambientMap_comp, hcomm, ambientMap_comp] at hbig
  exact exists_flat_embedded_baseChange J (ambientMap (CommRingCat.ofHom j)) _ _ _
    (ambientMap_cartesian (CommRingCat.ofHom j)) (ambientMap (CommRingCat.ofHom s)) _ _ hbig

/-- A lift over one prime-power modulus gives a lift over every shorter modulus. -/
theorem HasFlatEmbeddedLift.zmod_restrict
    {p a b : ℕ} {C : Scheme} {i : C ⟶ P3 (.of (ZMod p))}
    {red : ZMod (p ^ b) →+* ZMod p}
    (h : HasFlatEmbeddedLift i (CommRingCat.ofHom red))
    (hab : a ≤ b) (s : ZMod (p ^ a) →+* ZMod p) :
    HasFlatEmbeddedLift i (CommRingCat.ofHom s) := by
  let j := ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))
  apply h.restrict (CommRingCat.ofHom j)
  rw [← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom (Subsingleton.elim _ _)

/-- The finite-order obstruction excludes lifts over every mixed-characteristic
DVR, even after extending the residue field. -/
theorem NoTwiceOrderLift.noCharZeroLift
    {p : ℕ} {k : Type} [Field k] [CharP k p] {C : Scheme}
    {i : C ⟶ P3 (.of k)} (h : NoTwiceOrderLift p i) (hp : p.Prime) :
    NoCharZeroLift i := by
  intro K _ f R _ _ _ _ red hred hlift
  have hpK : (p : K) = 0 := by
    rw [← map_natCast f p, CharP.cast_eq_zero k p, map_zero]
  obtain ⟨π, e, hi, he, hπ, hpe⟩ := ramification_index red hp hpK
  exact h K f R red hred π e hi he hπ hpe (hlift.truncate hπ (Nat.succ_pos (2 * e)))

/-- At the unramified DVR `ℤ_[p]`, the forbidden length is three. -/
theorem NoTwiceOrderLift.no_zmod_cube {p : ℕ} [Fact p.Prime] {C : Scheme}
    {i : C ⟶ P3 (.of (ZMod p))} (h : NoTwiceOrderLift p i)
    (red : ZMod (p ^ 3) →+* ZMod p) :
    ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) := by
  intro hlift
  let redP : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have hπ : redP (p : ℤ_[p]) = 0 := by rw [map_natCast, CharP.cast_eq_zero]
  apply h (ZMod p) (RingHom.id _) ℤ_[p] redP (ZMod.ringHom_surjective redP)
    (p : ℤ_[p]) 1 PadicInt.irreducible_p (by decide) hπ
    (by simpa only [pow_one] using (Associated.refl (p : ℤ_[p])))
  apply hlift.zmod_baseChange
  rw [← map_natCast (truncMap (p : ℤ_[p]) 3), Nat.cast_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- The length-three obstruction at `p = 2` excludes every lift over `ZMod 8`. -/
theorem NoTwiceOrderLift.no_zmod_8 {C : Scheme}
    {i : C ⟶ P3 (.of (ZMod 2))} (h : NoTwiceOrderLift 2 i)
    (red : ZMod 8 →+* ZMod 2) :
    ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) :=
  h.no_zmod_cube red

/-- The unramified obstruction propagates to all prime-power lengths at least three. -/
theorem NoTwiceOrderLift.no_zmod_long {p a : ℕ} [Fact p.Prime] {C : Scheme}
    {i : C ⟶ P3 (.of (ZMod p))} (h : NoTwiceOrderLift p i) (ha : 3 ≤ a)
    (red : ZMod (p ^ a) →+* ZMod p) :
    ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom red) := by
  intro hlift
  let s := ZMod.castHom (dvd_pow_self p (show 3 ≠ 0 by decide)) (ZMod p)
  exact h.no_zmod_cube s (hlift.zmod_restrict ha s)

/-- The prime-power modulus admits a lift exactly through length two,
assuming a square-modulus lift and the finite-order obstruction. -/
theorem primeField_zmod_lift_iff {p a : ℕ} [Fact p.Prime] {C : Scheme}
    {i : C ⟶ P3 (.of (ZMod p))} {red₀ : ZMod (p ^ 2) →+* ZMod p}
    (hlift : HasFlatEmbeddedLift i (CommRingCat.ofHom red₀)) (hno : NoTwiceOrderLift p i)
    (red : ZMod (p ^ a) →+* ZMod p) :
    HasFlatEmbeddedLift i (CommRingCat.ofHom red) ↔ a ≤ 2 := by
  constructor
  · intro h
    by_contra! hle
    exact hno.no_zmod_long (Nat.succ_le_of_lt hle) red h
  · exact fun ha => hlift.zmod_restrict ha red

/-- A lift over `ZMod (p^2)` gives a lift at every positive length at most
`2e`, where `p` has valuation `e`, after any extension of the residue field. -/
theorem HasFlatEmbeddedLift.zmod_square_to_trunc
    {p : ℕ} {C : Scheme} {i : C ⟶ P3 (.of (ZMod p))}
    {red₀ : ZMod (p ^ 2) →+* ZMod p}
    (h : HasFlatEmbeddedLift i (CommRingCat.ofHom red₀))
    {K R : Type} [Field K] [CommRing R] (f : ZMod p →+* K)
    (red : R →+* K) {π : R} {e a : ℕ} (hπ : red π = 0)
    (hpe : Associated (p : R) (π ^ e)) (ha : 0 < a) (hle : a ≤ 2 * e) :
    HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
      (CommRingCat.ofHom (truncRed red hπ ha)) := by
  apply h.zmod_baseChange
  have hassoc : Associated ((p : R) ^ 2) (π ^ (2 * e)) := by
    simpa only [← pow_mul, Nat.mul_comm e 2] using (hpe.pow_pow (n := 2))
  rw [← map_natCast (truncMap π a), Nat.cast_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ((pow_dvd_pow π hle).trans hassoc.symm.dvd))

/-- The obstruction at length `2e+1` propagates to every greater length
by restricting a hypothetical lift along the quotient map. -/
theorem NoTwiceOrderLift.no_longer_trunc
    {p : ℕ} {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}
    (h : NoTwiceOrderLift p i)
    {K R : Type} [Field K] [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    (f : k →+* K) (red : R →+* K) (hred : Function.Surjective red)
    {π : R} {e a : ℕ} (hi : Irreducible π) (he : 0 < e) (hπ : red π = 0)
    (hpe : Associated (p : R) (π ^ e)) (ha : 0 < a) (hle : 2 * e + 1 ≤ a) :
    ¬ HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
      (CommRingCat.ofHom (truncRed red hπ ha)) := by
  intro hlift
  let j : Trunc π a →+* Trunc π (2 * e + 1) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π hle))
  apply h K f R red hred π e hi he hπ hpe
  apply hlift.restrict (CommRingCat.ofHom j)
  rw [← CommRingCat.ofHom_comp]
  congr 1
  apply RingHom.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa only [RingHom.comp_apply, j, Ideal.Quotient.factor_mk, truncMap] using
    (truncRed_map red hπ (Nat.succ_pos (2 * e)) r).trans (truncRed_map red hπ ha r).symm

/-- Given the square-modulus lift and the finite-order obstruction, the
allowable positive lengths over a DVR are exactly those at most `2e`. -/
theorem primeField_trunc_lift_iff
    {p : ℕ} [Fact p.Prime] {C : Scheme} {i : C ⟶ P3 (.of (ZMod p))}
    {red₀ : ZMod (p ^ 2) →+* ZMod p}
    (hlift : HasFlatEmbeddedLift i (CommRingCat.ofHom red₀)) (hno : NoTwiceOrderLift p i)
    {K R : Type} [Field K] [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    (f : ZMod p →+* K) (red : R →+* K) (hred : Function.Surjective red)
    {π : R} {e a : ℕ} (hi : Irreducible π) (he : 0 < e) (hπ : red π = 0)
    (hpe : Associated (p : R) (π ^ e)) (ha : 0 < a) :
    HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
      (CommRingCat.ofHom (truncRed red hπ ha)) ↔ a ≤ 2 * e := by
  constructor
  · intro h
    by_contra! hle
    exact hno.no_longer_trunc f red hred hi he hπ hpe ha (Nat.succ_le_of_lt hle) h
  · exact hlift.zmod_square_to_trunc f red hπ hpe ha

#print axioms HasFlatEmbeddedLift.zmod_restrict
#print axioms NoTwiceOrderLift.noCharZeroLift
#print axioms NoTwiceOrderLift.no_zmod_cube
#print axioms NoTwiceOrderLift.no_zmod_8
#print axioms NoTwiceOrderLift.no_zmod_long
#print axioms primeField_zmod_lift_iff
#print axioms HasFlatEmbeddedLift.zmod_square_to_trunc
#print axioms NoTwiceOrderLift.no_longer_trunc
#print axioms primeField_trunc_lift_iff

end HartshorneC
