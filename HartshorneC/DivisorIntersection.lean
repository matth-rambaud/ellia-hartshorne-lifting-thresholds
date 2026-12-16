module

public import HartshorneC.DivisorFlat
public import HartshorneC.LineFrames
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open IsDiscreteValuationRing

namespace HartshorneC

/-- Graded cancellation and a nonzero special fibre make the structure map
from the truncated DVR injective. -/
theorem trunc_algebraMap_injective_of_graded
    {R B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing B]
    (π : R) (hπ : Irreducible π) (n : ℕ) [Algebra (Trunc π n) B]
    (graded : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ i < n, ∀ x : B, t ^ i * x ∈ Ideal.span ({t ^ (i + 1)} : Set B) → t ∣ x)
    (hnonzero : ¬ algebraMap (Trunc π n) B (truncMap π n π) ∣ 1) :
    Function.Injective (algebraMap (Trunc π n) B) := by
  let q := truncMap π n
  let φ := algebraMap (Trunc π n) B
  let t := φ (q π)
  apply (injective_iff_map_eq_zero φ).mpr
  intro x hx
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x
  change q r = x at hr
  subst x
  by_contra hnz
  have hr₀ : r ≠ 0 := by
    intro hr
    exact hnz (hr ▸ map_zero q)
  obtain ⟨k, u, hu⟩ := eq_unit_mul_pow_irreducible hr₀ hπ
  have hk : k < n := by
    by_contra! hnk
    have hp : q π ^ n = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    apply hnz
    rw [hu, map_mul, map_pow, pow_eq_zero_of_le hnk hp, mul_zero]
  have ht : t ^ k = 0 := by
    have hprod : φ (q (u : R)) * t ^ k = 0 := by
      change φ (q r) = 0 at hx
      simpa only [hu, map_mul, map_pow, t] using hx
    exact ((u.isUnit.map q).map φ).mul_right_eq_zero.mp hprod
  apply hnonzero
  apply graded k hk 1
  rw [ht, zero_mul]
  exact Ideal.zero_mem _

/-- Cutting a flat algebra by a pair regular on the special fibre preserves
graded cancellation in the iterated principal quotient. -/
theorem graded_after_two_cuts
    {R B : Type} [CommRing R] [IsDomain R] [CommRing B]
    (π : R) (hπ : π ≠ 0) (n : ℕ) [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B]
    (a b : B)
    (ha : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, t ∣ a * x → t ∣ x)
    (hb : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, b * x ∈ Ideal.span ({a, t} : Set B) → x ∈ Ideal.span ({a, t} : Set B)) :
    let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
    let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
    let t := qᵦ (qₐ (algebraMap (Trunc π n) B (truncMap π n π)))
    ∀ i < n, ∀ x, t ^ i * x ∈ Ideal.span {t ^ (i + 1)} → t ∣ x := by
  let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
  let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
  let t := algebraMap (Trunc π n) B (truncMap π n π)
  have hb' : ∀ x, qₐ t ∣ qₐ b * x → qₐ t ∣ x := by
    intro x hdiv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul qₐ] at hdiv
    exact (quotient_dvd_iff_mem_span_pair a t y).mpr
      (hb y ((quotient_dvd_iff_mem_span_pair a t (b * y)).mp hdiv))
  exact graded_cancellation_mod_principal (qₐ t) (qₐ b) n
    (graded_cancellation_mod_principal t a n (flat_trunc_graded_cancellation π hπ n) ha) hb'

/-- At a nonempty special-fibre crossing cut out by two regular equations,
the coefficient map to the intersection algebra is injective. -/
theorem trunc_injective_after_two_cuts
    {R B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing B]
    (π : R) (hπ : Irreducible π) (n : ℕ)
    [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B] (a b : B)
    (ha : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, t ∣ a * x → t ∣ x)
    (hb : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, b * x ∈ Ideal.span ({a, t} : Set B) → x ∈ Ideal.span ({a, t} : Set B))
    (hne : let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
      let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
      ¬ qᵦ (qₐ (algebraMap (Trunc π n) B (truncMap π n π))) ∣ 1) :
    let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
    let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
    Function.Injective ((qᵦ.comp qₐ).comp (algebraMap (Trunc π n) B)) := by
  let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
  let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
  let φ := (qᵦ.comp qₐ).comp (algebraMap (Trunc π n) B)
  let := φ.toAlgebra
  exact trunc_algebraMap_injective_of_graded π hπ n
    (graded_after_two_cuts π hπ.ne_zero n a b ha hb) hne

/-- Surjectivity onto the quotient by a nilpotent image of the parameter
implies surjectivity onto the entire algebra. -/
theorem ringHom_surjective_of_surjective_mod_nilpotent
    {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (t : A) (n : ℕ) (hn : φ t ^ n = 0)
    (hs : Function.Surjective
      ((Ideal.Quotient.mk (Ideal.span ({φ t} : Set B))).comp φ)) :
    Function.Surjective φ := by
  have hstep (b : B) : ∃ a : A, ∃ c : B, b = φ a + φ t * c := by
    let q := Ideal.Quotient.mk (Ideal.span ({φ t} : Set B))
    obtain ⟨a, ha⟩ := hs (q b)
    change q (φ a) = q b at ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha.symm)
    exact ⟨a, c, by linear_combination hc⟩
  have hpow (k : ℕ) (b : B) : ∃ a : A, ∃ c : B, b = φ a + φ t ^ k * c := by
    induction k with
    | zero => exact ⟨0, b, by simp⟩
    | succ k ih =>
        obtain ⟨a, c, hbc⟩ := ih
        obtain ⟨d, e, hce⟩ := hstep c
        refine ⟨a + t ^ k * d, e, ?_⟩
        rw [hbc, hce, map_add, map_mul, map_pow, pow_succ]
        ring
  intro b
  obtain ⟨a, c, ha⟩ := hpow n b
  rw [hn, zero_mul, add_zero] at ha
  exact ⟨a, ha.symm⟩

/-- If the intersection algebra on the special fibre is generated by its
unit over the residue field, the coefficient map to the intersection
algebra on the thickening is bijective. -/
theorem trunc_bijective_after_two_cuts
    {R B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing B]
    (π : R) (hπ : Irreducible π) (n : ℕ)
    [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B] (a b : B)
    (ha : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, t ∣ a * x → t ∣ x)
    (hb : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, b * x ∈ Ideal.span ({a, t} : Set B) → x ∈ Ideal.span ({a, t} : Set B))
    (hne : let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
      let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
      ¬ qᵦ (qₐ (algebraMap (Trunc π n) B (truncMap π n π))) ∣ 1)
    (hs : let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
      let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
      let φ := (qᵦ.comp qₐ).comp (algebraMap (Trunc π n) B)
      Function.Surjective
        ((Ideal.Quotient.mk (Ideal.span {φ (truncMap π n π)})).comp φ)) :
    let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
    let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
    Function.Bijective ((qᵦ.comp qₐ).comp (algebraMap (Trunc π n) B)) := by
  let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
  let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
  let φ := (qᵦ.comp qₐ).comp (algebraMap (Trunc π n) B)
  let := φ.toAlgebra
  exact ⟨trunc_injective_after_two_cuts π hπ n a b ha hb hne,
    ringHom_surjective_of_surjective_mod_nilpotent φ (truncMap π n π) n
      (trunc_parameter_pow_eq_zero π n) hs⟩

end HartshorneC
