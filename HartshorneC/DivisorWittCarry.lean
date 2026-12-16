module

public import HartshorneC.DivisorWittQuadratic

@[expose] public section

namespace HartshorneC.WittCurve

variable {A R : Type*} [CommRing A] [CommRing R] [CharP R 2]

/-- The two exactness properties of reduction in a flat first Witt lift.
The second property makes division by two well-defined after reduction. -/
structure ExactReductionByTwo (red : A →+* R) : Prop where
  kernel_eq_doubles : ∀ a : A, red a = 0 ↔ ∃ b : A, a = 2 * b
  double_eq_iff : ∀ a b : A, (2 : A) * a = 2 * b ↔ red a = red b

namespace ExactReductionByTwo

variable {red : A →+* R} (hred : ExactReductionByTwo red)
include hred

theorem two_mul_two_eq_zero : (2 : A) * 2 = 0 := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hmap : red (2 : A) = red 0 := by
    calc
      _ = (2 : R) := map_natCast red 2
      _ = _ := by rw [htwo, map_zero]
  simpa only [mul_zero] using (hred.double_eq_iff 2 0).mpr hmap

/-- Squares in a first Witt lift depend only on the residue of their input. -/
theorem square_eq_of_reduce_eq {a b : A} (h : red a = red b) : a ^ 2 = b ^ 2 := by
  obtain ⟨e, he⟩ := (hred.kernel_eq_doubles (a - b)).mp (by simp [h])
  have hs : a = b + 2 * e := by linear_combination he
  rw [hs]
  linear_combination (b * e + e ^ 2) * hred.two_mul_two_eq_zero

omit [CharP R 2] in
/-- The two frame errors can be divided by two once, independently of the
coordinate whose lift will be compared. -/
theorem exists_transition_errors (lam z Z c d e u : A)
    (hlam : red lam = red c ^ 2 + red d ^ 2 * red z)
    (hlamZ : red (lam * Z) = red e ^ 2 + red u ^ 2 * red z) :
    ∃ v w : A, lam - c ^ 2 - d ^ 2 * z = 2 * v ∧ lam * Z - e ^ 2 - u ^ 2 * z = 2 * w := by
  have h₁ : red (lam - c ^ 2 - d ^ 2 * z) = 0 := by
    simp only [map_sub, map_pow, map_mul, hlam]
    ring
  have h₂ : red (lam * Z - e ^ 2 - u ^ 2 * z) = 0 := by
    simp only [map_sub, hlamZ, map_pow, map_mul]
    ring
  obtain ⟨v, hv⟩ := (hred.kernel_eq_doubles _).mp h₁
  obtain ⟨w, hw⟩ := (hred.kernel_eq_doubles _).mp h₂
  exact ⟨v, w, hv, hw⟩

/-- The actual difference of the two squared lifts is twice the carry.
This equality is in the lifting ring before any division or reduction. -/
theorem carry_eq_double (lam z Z c d e u v w a b ap bp : A)
    (hv : lam - c ^ 2 - d ^ 2 * z = 2 * v)
    (hw : lam * Z - e ^ 2 - u ^ 2 * z = 2 * w)
    (ha : red a = red c * red ap + red e * red bp)
    (hb : red b = red d * red ap + red u * red bp) :
    (a ^ 2 + z * b ^ 2) - lam * (ap ^ 2 + Z * bp ^ 2) =
      2 * ((c * e + d * u * z) * ap * bp - v * ap ^ 2 - w * bp ^ 2) := by
  have ha' : a ^ 2 = (c * ap + e * bp) ^ 2 :=
    hred.square_eq_of_reduce_eq (by simpa only [map_add, map_mul] using ha)
  have hb' : b ^ 2 = (d * ap + u * bp) ^ 2 :=
    hred.square_eq_of_reduce_eq (by simpa only [map_add, map_mul] using hb)
  rw [ha', hb']
  linear_combination -(ap ^ 2) * hv - (bp ^ 2) * hw

/-- Every lift of the divided discrepancy reduces to the same carry. -/
theorem carry_after_dividing (lam z Z c d e u v w a b ap bp divided : A)
    (hv : lam - c ^ 2 - d ^ 2 * z = 2 * v)
    (hw : lam * Z - e ^ 2 - u ^ 2 * z = 2 * w)
    (ha : red a = red c * red ap + red e * red bp)
    (hb : red b = red d * red ap + red u * red bp)
    (hdiv : (a ^ 2 + z * b ^ 2) - lam * (ap ^ 2 + Z * bp ^ 2) = 2 * divided) :
    red divided = (red c * red e + red d * red u * red z) * red ap * red bp +
      red v * red ap ^ 2 + red w * red bp ^ 2 := by
  have h := hdiv.symm.trans (hred.carry_eq_double lam z Z c d e u v w a b ap bp hv hw ha hb)
  simpa only [map_sub, map_add, map_mul, map_pow, sub_eq_add_of_charTwo] using
    (hred.double_eq_iff _ _).mp h

/-- The four local lifts admit divided differences simultaneously. -/
theorem exists_divided_differences (lam z Z c d e u : A) (a b ap bp : Fin 4 → A)
    (hLam : red lam = red c ^ 2 + red z * red d ^ 2)
    (hLamZ : red lam * red Z = red e ^ 2 + red z * red u ^ 2)
    (ha : ∀ i, red (a i) = red c * red (ap i) + red e * red (bp i))
    (hb : ∀ i, red (b i) = red d * red (ap i) + red u * red (bp i)) :
    ∃ divided : Fin 4 → A, ∀ i,
      ((a i) ^ 2 + z * (b i) ^ 2) - lam * ((ap i) ^ 2 + Z * (bp i) ^ 2) = 2 * divided i := by
  obtain ⟨v, w, hv, hw⟩ := hred.exists_transition_errors lam z Z c d e u
    (by simpa only [mul_comm (red z)] using hLam)
    (by simpa only [map_mul, mul_comm (red z)] using hLamZ)
  refine ⟨fun i => (c * e + d * u * z) * ap i * bp i - v * (ap i) ^ 2 - w * (bp i) ^ 2, ?_⟩
  exact fun i => hred.carry_eq_double lam z Z c d e u v w (a i) (b i) (ap i) (bp i) hv hw (ha i) (hb i)

end ExactReductionByTwo

omit [CharP R 2] in
/-- Contracting the carry removes both frame-error terms, since their two
square rows lie in the annihilator of the dual section. -/
theorem contract_reduced_carry (g ap bp difference : Fin 4 → R) (α v w : R)
    (ha : dot g (squareRow ap) = 0) (hb : dot g (squareRow bp) = 0)
    (hcarry : ∀ i, difference i = α * ap i * bp i + v * (ap i) ^ 2 + w * (bp i) ^ 2) :
    dot g difference = α * rootContraction g ap bp := by
  simp only [dot, hcarry, rootContraction]
  simp only [dot, squareRow] at ha hb
  linear_combination v * ha + w * hb

/-- Contract the actual divided local differences in the lifting ring. -/
theorem contract_actual_carry {red : A →+* R} (hred : ExactReductionByTwo red)
    (lam z Z c d e u v w : A) (a b ap bp divided : Fin 4 → A) (g : Fin 4 → R)
    (hv : lam - c ^ 2 - d ^ 2 * z = 2 * v)
    (hw : lam * Z - e ^ 2 - u ^ 2 * z = 2 * w)
    (ha : ∀ i, red (a i) = red c * red (ap i) + red e * red (bp i))
    (hb : ∀ i, red (b i) = red d * red (ap i) + red u * red (bp i))
    (hdiv : ∀ i, ((a i) ^ 2 + z * (b i) ^ 2) - lam * ((ap i) ^ 2 + Z * (bp i) ^ 2) =
      2 * divided i)
    (hga : dot g (squareRow fun i => red (ap i)) = 0)
    (hgb : dot g (squareRow fun i => red (bp i)) = 0) :
    dot g (fun i => red (divided i)) =
      (red c * red e + red d * red u * red z) *
        rootContraction g (fun i => red (ap i)) (fun i => red (bp i)) := by
  exact contract_reduced_carry _ _ _ _ _ _ _ hga hgb fun i =>
    hred.carry_after_dividing lam z Z c d e u v w (a i) (b i) (ap i) (bp i) (divided i)
      hv hw (ha i) (hb i) (hdiv i)

#print axioms ExactReductionByTwo.carry_after_dividing
#print axioms contract_actual_carry

end HartshorneC.WittCurve
