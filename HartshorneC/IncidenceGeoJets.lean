module

public import HartshorneC.IncidencePrimeSurface
public import HartshorneC.IncidencePrimeInterpolationDescent

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial

variable {k K : Type} [Field k] [Field K]

/-- At a zero of a form, multiplying by a power of a nonzero coordinate
raises the degree and scales its derivative vector by a nonzero scalar. -/
theorem incidenceGeo_raiseDegree (f : k →+* K) (I : Ideal (Poly k))
    {F : Poly k} {e D : ℕ} (hI : F ∈ I) (hF : F.IsHomogeneous e) (hD : e ≤ D)
    (v : Fin 4 → K) (hv : eval₂ f v F = 0) (j : Fin 4) (hj : v j ≠ 0) :
    ∃ G ∈ I, G.IsHomogeneous D ∧ ∃ c : K, c ≠ 0 ∧
      ∀ l, eval₂ f v (pderiv l G) = c * eval₂ f v (pderiv l F) := by
  let G := X j ^ (D - e) * F
  refine ⟨G, I.mul_mem_left _ hI, ?_, v j ^ (D - e), pow_ne_zero _ hj, ?_⟩
  · have hh := ((isHomogeneous_X (R := k) j).pow (D - e)).mul hF
    simpa [G, Nat.sub_add_cancel hD] using hh
  · intro l
    change eval₂Hom f v (pderiv l (X j ^ (D - e) * F)) = _
    simp only [pderiv_mul, map_add, map_mul]
    rw [map_pow (eval₂Hom f v) (X j), eval₂Hom_X']
    have hv' : eval₂Hom f v F = 0 := hv
    rw [hv']
    simp [mul_comm]

/-- Away from the common zero set of an ideal, the ideal forms (X_j F^p)
supply four independent partial-derivative directions. -/
theorem incidenceGeo_offIdealDirections {p e : ℕ} [Fact p.Prime] [CharP k p]
    (f : k →+* K) (I : Ideal (Poly k)) {F : Poly k}
    (hI : F ∈ I) (hF : F.IsHomogeneous e) (v : Fin 4 → K) (hv : eval₂ f v F ≠ 0) :
    ∃ G : Fin 4 → Poly k, (∀ j, G j ∈ I ∧ (G j).IsHomogeneous (e * p + 1)) ∧
      ∃ c : K, c ≠ 0 ∧
        ∀ j l, eval₂ f v (pderiv l (G j)) = if l = j then c else 0 := by
  classical
  let H (j l : Fin 4) : Poly k := if l = j then F else 0
  let G (j : Fin 4) := primeForm p (H j)
  have hG (j : Fin 4) : G j = X j * F ^ p := by
    unfold G primeForm
    rw [Finset.sum_eq_single j]
    · simp [H]
    · intro l hl hlj
      simp [H, hlj, (Fact.out : p.Prime).ne_zero]
    · simp
  refine ⟨G, ?_, eval₂ f v F ^ p, pow_ne_zero _ hv, ?_⟩
  · intro j
    refine ⟨?_, primeForm_homogeneous (H j) ?_⟩
    · rw [hG]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
      rw [hn, pow_succ]
      exact I.mul_mem_left _ (I.mul_mem_left _ hI)
    · intro l
      by_cases hl : l = j
      · simpa [H, hl] using hF
      · simp [H, hl, isHomogeneous_zero]
  · intro j l
    change eval₂Hom f v (pderiv l (primeForm p (H j))) = _
    rw [pderiv_primeForm (p := p), map_pow]
    by_cases hl : l = j
    · simp [H, hl]
    · simp [H, hl, (Fact.out : p.Prime).ne_zero]


/-- The derivative of the (p)-th power of a weight vanishes. -/
theorem incidenceGeo_weightDerivative {p : ℕ} [CharP k p]
    (f : k →+* K) (v : Fin 4 → K) (G H : Poly k) (j : Fin 4) :
    eval₂ f v (pderiv j (H ^ p * G)) =
      eval₂ f v H ^ p * eval₂ f v (pderiv j G) := by
  have hp : pderiv j (H ^ p) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (Poly k), CharP.cast_eq_zero, zero_smul]
  change eval₂Hom f v (pderiv j (H ^ p * G)) = _
  simp only [pderiv_mul, hp, zero_mul, zero_add, map_mul, map_pow]
  rfl

/-- Scalar interpolation at finitely many points gives simultaneous
interpolation of gradient vectors in the spans of the given ideal forms. -/
theorem incidenceGeo_interpolateGradient {p d e : ℕ} [CharP k p]
    {α β : Type} [Fintype α] {κ : β → Type} [∀ x, Field (κ x)]
    (f : ∀ x, k →+* κ x) (v : ∀ x, Fin 4 → κ x) (I : Ideal (Poly k))
    (G : α → Poly k) (hG : ∀ a, G a ∈ I ∧ (G a).IsHomogeneous d)
    (hpow : ∀ x, Function.Surjective (fun z : κ x => z ^ p))
    (hweight : ∀ c : (x : β) → κ x, ∃ H : Poly k, H.IsHomogeneous e ∧
      ∀ x, eval₂ (f x) (v x) H = c x)
    (c : (x : β) → α → κ x) :
    ∃ F ∈ I, F.IsHomogeneous (e * p + d) ∧
      ∀ x j, eval₂ (f x) (v x) (pderiv j F) =
        ∑ a, c x a * eval₂ (f x) (v x) (pderiv j (G a)) := by
  classical
  choose r hr using fun x a => hpow x (c x a)
  choose H hH hval using fun a => hweight (fun x => r x a)
  refine ⟨∑ a, H a ^ p * G a, I.sum_mem fun a _ => I.mul_mem_left _ (hG a).1,
    IsHomogeneous.sum _ _ _ (fun a _ => ((hH a).pow p).mul (hG a).2), ?_⟩
  intro x j
  change eval₂Hom (f x) (v x) (pderiv j (∑ a, H a ^ p * G a)) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change eval₂ (f x) (v x) (pderiv j (H a ^ p * G a)) = _
  rw [incidenceGeo_weightDerivative, hval, show r x a ^ p = c x a from hr x a]


/-- Homogeneous scalar interpolation on a finite Galois-stable family of
distinct projective representatives with compatible prescribed values. -/
theorem incidenceGeo_interpolateWeights [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    {β : Type} [Fintype β] (z : β → Fin 4 → K) (c : β → K)
    {D : ℕ} (hD : Fintype.card β ≤ D) (hz : ∀ r, z r ≠ 0)
    (hs : ∀ r s, r ≠ s → z r ∉ Submodule.span K {z s})
    (hpoint : ∀ (σ : Gal(K/k)) r, ∃ r', σ.toRingHom ∘ z r' = z r ∧ σ (c r') = c r) :
    ∃ H : Poly k, H.IsHomogeneous D ∧ ∀ r, eval₂ (algebraMap k K) (z r) H = c r := by
  let L : Fin 0 → LineFrame K := Fin.elim0
  let covector : Fin 0 → Fin 1 → Fin 4 → K := Fin.elim0
  let w (r : β) (_ : Fin 4) := c r
  obtain ⟨H, hH, _, hval, _⟩ :=
    exists_primeForms_interpolant_descended L z w covector 0 (by simpa using hD) hz hs
      (fun a => Fin.elim0 a) (fun _ a => Fin.elim0 a) hpoint
  exact ⟨H 0, hH 0, fun r => by simpa only [eval_map] using hval r⟩


/-- Away from the common zeros, the gradients of ideal forms span the full
four-dimensional space in all sufficiently large degrees congruent to one. -/
theorem incidenceGeo_offIdealSpan {p e : ℕ} [Fact p.Prime] [CharP k p]
    (f : k →+* K) (I : Ideal (Poly k)) {F : Poly k}
    (hI : F ∈ I) (hF : F.IsHomogeneous e) (v : Fin 4 → K) (hv : eval₂ f v F ≠ 0)
    (j : Fin 4) (hj : v j ≠ 0) (m : ℕ) :
    Submodule.span K {w : Fin 4 → K | ∃ G ∈ I, G.IsHomogeneous ((e + m) * p + 1) ∧
        ∀ l, eval₂ f v (pderiv l G) = w l} = ⊤ := by
  classical
  let A := F * X j ^ m
  have hA : eval₂ f v A ≠ 0 := by
    change eval₂Hom f v (F * X j ^ m) ≠ 0
    rw [map_mul, map_pow, eval₂Hom_X']
    exact mul_ne_zero hv (pow_ne_zero _ hj)
  obtain ⟨G, hG, c, hc, hder⟩ :=
    incidenceGeo_offIdealDirections (p := p) f I (I.mul_mem_right (X j ^ m) hI)
      (hF.mul ((isHomogeneous_X (R := k) j).pow m)) v hA
  apply top_unique
  intro w _
  let g (r : Fin 4) (l : Fin 4) : K := if l = r then c else 0
  have hg (r : Fin 4) : g r ∈ Submodule.span K {w : Fin 4 → K | ∃ G ∈ I,
      G.IsHomogeneous ((e + m) * p + 1) ∧ ∀ l, eval₂ f v (pderiv l G) = w l} :=
    Submodule.subset_span ⟨G r, (hG r).1, by simpa only [one_mul] using (hG r).2, hder r⟩
  have hw : w = ∑ r : Fin 4, (w r / c) • g r := by
    funext l
    simp [g, Finset.sum_ite_eq, div_mul_cancel₀ _ hc]
  rw [hw]
  exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (hg r))

end HartshorneC
