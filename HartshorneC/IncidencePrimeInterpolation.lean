module

public import HartshorneC.IncidencePrimeSurfacePower
import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial
open scoped Matrix

variable {K α β γ : Type} [Field K] [Fintype α] [Fintype β]

private theorem exists_projectivePointSeparator (v w : Fin 4 → K)
    (h : v ∉ Submodule.span K {w}) :
    ∃ ℓ : Poly K, ℓ.IsHomogeneous 1 ∧ eval w ℓ = 0 ∧ eval v ℓ ≠ 0 := by
  let S := Submodule.span K {w}
  have he : ∃ f : Module.Dual K (Fin 4 → K), f ∈ S.dualAnnihilator ∧ f v ≠ 0 := by
    by_contra! h'
    exact h ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S v).mp h')
  obtain ⟨f, hf, hv⟩ := he
  let a := (dotProductEquiv K (Fin 4)).symm f
  have ha (u : Fin 4 → K) : a ⬝ᵥ u = f u := by
    change dotProductEquiv K (Fin 4) a u = f u
    simp [a]
  refine ⟨linearPolynomial a, linearPolynomial_homogeneous a, ?_, ?_⟩
  · rw [eval_linearPolynomial, ha]
    exact (Submodule.mem_dualAnnihilator f).mp hf w (Submodule.subset_span (by simp))
  · simpa only [eval_linearPolynomial, ha] using hv

/-- Homogeneous interpolation weights at distinct projective points can
also be made to vanish along each marked line missing the point. -/
theorem exists_primeInterpolationWeight (L : α → LineFrame K) (z : β → Fin 4 → K)
    (hz : ∀ r, z r ≠ 0)
    (hs : ∀ r s, r ≠ s → z r ∉ Submodule.span K {z s})
    (r : β) {D : ℕ} (hD : Fintype.card α + Fintype.card β ≤ D) :
    ∃ W : Poly K, W.IsHomogeneous D ∧ eval (z r) W = 1 ∧
      (∀ s, s ≠ r → eval (z s) W = 0) ∧
      ∀ a, z r ∉ (L a).frameSpan → W ∈ (L a).homogeneousIdeal := by
  classical
  let misses : α ⊕ β → Prop
    | .inl a => z r ∉ (L a).frameSpan
    | .inr s => s ≠ r
  let vanishes : α ⊕ β → Poly K → Prop
    | .inl a, q => q ∈ (L a).homogeneousIdeal
    | .inr s, q => eval (z s) q = 0
  let s := Finset.univ.filter misses
  have hm (x : α ⊕ β) : x ∈ s ↔ misses x := by simp [s]
  have hex (x : α ⊕ β) : ∃ ℓ : Poly K,
      x ∈ s → ℓ.IsHomogeneous 1 ∧ eval (z r) ℓ ≠ 0 ∧ vanishes x ℓ := by
    by_cases h : x ∈ s
    · cases x with
      | inl a =>
        obtain ⟨ℓ, hℓ, hdeg, hne⟩ :=
          (L a).exists_separatingLinearPolynomial (z r) ((hm _).mp h)
        exact ⟨ℓ, fun _ => ⟨hdeg, hne, hℓ⟩⟩
      | inr t =>
        have htr : t ≠ r := (hm _).mp h
        obtain ⟨ℓ, hdeg, hzero, hne⟩ := exists_projectivePointSeparator (z r) (z t)
          (hs r t htr.symm)
        exact ⟨ℓ, fun _ => ⟨hdeg, hne, hzero⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose ℓ hℓ using hex
  obtain ⟨j, hj⟩ : ∃ j, z r j ≠ 0 := by
    by_contra! f
    exact hz r (funext f)
  let V := ∏ x ∈ s, ℓ x
  let U := V * X j ^ (D - s.card)
  let c := (eval (z r) U)⁻¹
  have hcard : s.card ≤ D := (Finset.card_le_univ s).trans (by simpa using hD)
  have hV : V.IsHomogeneous s.card := by
    simpa using IsHomogeneous.prod s ℓ (fun _ => 1) (fun x hx => (hℓ x hx).1)
  have hU : U.IsHomogeneous D := by
    simpa [U, Nat.add_sub_of_le hcard] using hV.mul ((isHomogeneous_X (R := K) j).pow
      (D - s.card))
  have hneV : eval (z r) V ≠ 0 := by
    dsimp [V]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun x hx => (hℓ x hx).2.1)
  have hneU : eval (z r) U ≠ 0 := by
    simpa only [U, map_mul, map_pow, eval_X] using mul_ne_zero hneV (pow_ne_zero _ hj)
  refine ⟨C c * U, hU.C_mul c, ?_, ?_, ?_⟩
  · rw [map_mul, eval_C]
    exact inv_mul_cancel₀ hneU
  · intro t htr
    have ht : Sum.inr t ∈ s := (hm _).mpr htr
    have hzero : eval (z t) (ℓ (Sum.inr t)) = 0 := (hℓ _ ht).2.2
    simp only [U, V, map_mul, ← Finset.mul_prod_erase s ℓ ht, hzero, zero_mul, mul_zero]
  · intro a ha
    have ha' : Sum.inl a ∈ s := (hm _).mpr ha
    have hmem : ℓ (Sum.inl a) ∈ (L a).homogeneousIdeal := (hℓ _ ha').2.2
    have hVmem : V ∈ (L a).homogeneousIdeal := by
      dsimp [V]
      rw [← Finset.mul_prod_erase s ℓ ha']
      exact (L a).homogeneousIdeal.mul_mem_right _ hmem
    exact (L a).homogeneousIdeal.mul_mem_left _
      ((L a).homogeneousIdeal.mul_mem_right _ hVmem)

/-- Interpolate prescribed polynomial-vector values at finitely many projective
points. A line imposes any family of covector equations, and prescribed values
need satisfy those equations only on lines through their points. -/
theorem exists_primeForms_interpolant (L : α → LineFrame K) (z w : β → Fin 4 → K)
    (covector : α → γ → Fin 4 → K) (hz : ∀ r, z r ≠ 0)
    (hs : ∀ r s, r ≠ s → z r ∉ Submodule.span K {z s})
    (hw : ∀ a r g, z r ∈ (L a).frameSpan → covector a g ⬝ᵥ w r = 0)
    {D : ℕ} (hD : Fintype.card α + Fintype.card β ≤ D) :
    ∃ G : Fin 4 → Poly K, (∀ j, (G j).IsHomogeneous D) ∧
      (∀ r j, eval (z r) (G j) = w r j) ∧
      (∀ j, (∀ r, w r j = 0) → G j = 0) ∧
      ∀ a g, (L a).annihilatesForms (covector a g) G := by
  classical
  choose W hW using fun r => exists_primeInterpolationWeight L z hz hs r hD
  let G (j : Fin 4) := ∑ r, C (w r j) * W r
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro j
    exact IsHomogeneous.sum _ _ _ (fun r _ => ((hW r).1).C_mul (w r j))
  · intro r j
    simp only [G, map_sum, map_mul, eval_C]
    rw [Finset.sum_eq_single r]
    · rw [(hW r).2.1, mul_one]
    · intro s _ hsr
      rw [(hW s).2.2.1 r hsr.symm, mul_zero]
    · simp
  · intro j hj
    simp [G, hj]
  · intro a g
    let c := covector a g
    let R := (L a).lineGradedMap.toRingHom
    change ∑ j, C (c j) * R (G j) = 0
    calc
      _ = ∑ j : Fin 4, ∑ r : β, C (c j * w r j) * R (W r) := by
        simp only [G, map_sum, map_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro r _
        have hC : R (C (w r j)) = C (w r j) := (L a).lineGradedMap_C (w r j)
        rw [hC, mul_assoc]
      _ = ∑ r, C (c ⬝ᵥ w r) * R (W r) := by
        rw [Finset.sum_comm]
        simp only [dotProduct, map_sum, Finset.sum_mul]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        by_cases h : z r ∈ (L a).frameSpan
        · rw [show c ⬝ᵥ w r = 0 from hw a r g h, map_zero, zero_mul]
        · have hR : R (W r) = 0 := (hW r).2.2.2 a h
          rw [hR, mul_zero]

end HartshorneC
