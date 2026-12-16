module

public import HartshorneC.IncidenceAdaptedConfiguration
public import HartshorneC.Ramification
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! No lift of the marked line configuration past the ramification index. -/

@[expose] public section

namespace HartshorneC

open IsLocalRing

variable {R A k K : Type} [CommRing R] [CommRing A] [Field k] [Field K]
  {p : ℕ} {ι : ZMod p →+* k}

theorem truncRed_isLocalHom [IsLocalRing R] {red : R →+* K}
    (hs : Function.Surjective red) {π : R} (hπ : red π = 0)
    {n : ℕ} (hn : 0 < n) :
    IsLocalHom (truncRed red hπ hn) := by
  constructor
  intro a hu
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have : IsLocalHom red := IsLocalHom.of_surjective _ hs
  change IsUnit (truncRed red hπ hn (truncMap π n x)) at hu
  rw [truncRed_map] at hu
  exact (isUnit_of_map_unit red _ hu).map (truncMap π n)

theorem truncRed_ker [IsDomain R] [IsDiscreteValuationRing R] {red : R →+* K}
    (hs : Function.Surjective red) {π : R} (hi : Irreducible π) (hπ : red π = 0)
    {n : ℕ} (hn : 0 < n) :
    RingHom.ker (truncRed red hπ hn) = Ideal.span {truncMap π n π} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hx : x ∈ RingHom.ker red := by
      change truncRed red hπ hn (truncMap π n x) = 0 at ha
      rwa [truncRed_map, ← RingHom.mem_ker] at ha
    rw [ker_eq_maximalIdeal red hs, hi.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
    exact Ideal.mem_span_singleton.mpr (map_dvd (truncMap π n) hx)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, truncRed_map, hπ]

namespace Configuration

/-- The basis of each line can be chosen independently after reduction.
Crossings are required only for edges of the specified configuration. -/
def HasLineLift (D : Configuration ι) (η : k →+* K) (s : A →+* K) : Prop :=
  ∃ (left : Option (PrimePoint p) → LineFrame A) (right : Bool ⊕ PrimeLine p → LineFrame A),
    (∀ i, ((left i).map s).HasRebase ((D.leftLine i).map η)) ∧
    (∀ L, ((right L).map s).HasRebase ((D.rightLine L).map η)) ∧
    ∀ i L, edge ι i L → (left i).crosses (right L)

theorem HasLineLift.forces_characteristic {D : Configuration ι} {η : k →+* K}
    {s : A →+* K} [IsLocalHom s] (hs : Function.Surjective s)
    (h : D.HasLineLift η s) : (p : A) = 0 := by
  obtain ⟨left, right, hl, hr, hc⟩ := h
  exact D.forces_characteristic_of_reduced_rebases η s hs left right hl hr hc

theorem no_lift_after_index [IsDomain R] [IsDiscreteValuationRing R]
    (D : Configuration ι) (η : k →+* K) {red : R →+* K} (hs : Function.Surjective red)
    {π : R} (hi : Irreducible π) (hπ : red π = 0) {e : ℕ}
    (he : Associated (p : R) (π ^ e)) {n : ℕ} (hn : e < n) :
    ¬ D.HasLineLift η (truncRed red hπ (Nat.zero_lt_of_lt hn)) := by
  intro hl
  have := truncRed_isLocalHom hs hπ (Nat.zero_lt_of_lt hn)
  have hz := hl.forces_characteristic (truncRed_surjective hs _ _)
  exact hn.not_ge ((trunc_char_iff hi he n).mp hz)

theorem no_charZero_line_lift [CharZero A] [IsLocalRing A]
    (D : Configuration ι) (hp : p.Prime) (η : k →+* K) (s : A →+* K)
    (hs : Function.Surjective s) : ¬ D.HasLineLift η s := by
  intro h
  have := IsLocalHom.of_surjective s hs
  exact Nat.cast_ne_zero.mpr hp.ne_zero (h.forces_characteristic hs)

end Configuration

/-- In every positive characteristic there is a marked line arrangement
over the algebraic closure whose incidences cannot lift to any
characteristic-zero local ring, even after extending the residue field. -/
theorem exists_nonlifting_configuration (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    let k := AlgebraicClosure (ZMod p)
    ∃ D : Configuration (ZMod.castHom (dvd_refl p) k),
      Pairwise (fun i j => (D.leftLine i).skew (D.leftLine j)) ∧
      Pairwise (fun i j => (D.rightLine i).skew (D.rightLine j)) ∧
      (∀ i L, (D.leftLine i).crosses (D.rightLine L) ↔
        Configuration.edge (ZMod.castHom (dvd_refl p) k) i L) ∧
      ∀ (K : Type) [Field K] (η : k →+* K) (A : Type) [CommRing A] [IsLocalRing A]
        [CharZero A] (s : A →+* K), Function.Surjective s → ¬ D.HasLineLift η s := by
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨D⟩ := exists_configuration (k := k) (p := p)
  exact ⟨D, D.left_skew, D.right_skew, D.crosses_iff_edge,
    fun _ _ η _ _ _ _ s hs => D.no_charZero_line_lift hp η s hs⟩

end HartshorneC
