module

public import HartshorneC.IncidencePrimeNormalize
public import HartshorneC.IncidencePrimeChartCover
public import HartshorneC.IncidencePrimeInterpolationDescent
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial
open scoped Matrix

variable {k K α : Type} [Field k] [Field K]
variable {L : α → LineFrame K} {covector : α → Fin 2 → Fin 4 → K}

theorem primePointAllows_normalize {i : Fin 4} {v : Fin 4 → K} (hv : v ≠ 0)
    (h : primePointAllows L covector i v) :
    primePointAllows L covector i (primeNormalize v) := by
  obtain ⟨w, hw₀, hwi, hw⟩ := h
  refine ⟨w, hw₀, hwi, fun a g ha => hw a g ?_⟩
  rw [primeNormalize_rescale v hv]
  exact (L a).frameSpan.smul_mem _ ha

theorem primePointAllows_map_equiv (e : K ≃+* K)
    (hline : ∀ a g, ∃ a' g', (L a').map e.toRingHom = L a ∧
      e.toRingHom ∘ covector a' g' = covector a g)
    {i : Fin 4} {v : Fin 4 → K} (h : primePointAllows L covector i v) :
    primePointAllows L covector i (e.toRingHom ∘ v) := by
  obtain ⟨w, hw₀, hwi, hw⟩ := h
  refine ⟨e.toRingHom ∘ w, ?_, ?_, ?_⟩
  · intro j hj
    rw [Function.comp_apply, hw₀ j hj, map_zero]
  · simpa only [Function.comp_apply, map_zero] using e.toRingHom.injective.ne hwi
  · intro a g ha
    obtain ⟨a', g', hA, hg⟩ := hline a g
    rw [← hA, primeFrameSpan_map_equiv_iff] at ha
    have ha' : v ∈ (L a').frameSpan := by
      convert ha using 1
      funext j
      simp
    rw [← hg]
    have h := congrArg e.toRingHom (hw a' g' ha')
    simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, map_zero] using h

theorem primePointAllows_value {i : Fin 4} {v : Fin 4 → K}
    (h : primePointAllows L covector i v) (c : K) :
    ∃ w : Fin 4 → K, (∀ j : Fin 4, (j : ℕ) < i → w j = 0) ∧ w i = c ∧
      ∀ a g, v ∈ (L a).frameSpan → covector a g ⬝ᵥ w = 0 := by
  obtain ⟨w, hw₀, hwi, hw⟩ := h
  let t := c * (w i)⁻¹
  refine ⟨t • w, ?_, ?_, ?_⟩
  · intro j hj
    simp [hw₀ j hj]
  · simp [t, mul_assoc, inv_mul_cancel₀ hwi]
  · intro a g ha
    rw [dotProduct_smul, hw a g ha, smul_zero]

section FiniteGalois

variable [Algebra k K] [FiniteDimensional k K] [IsGalois k K] [Fintype α]

/-- Interpolation over the base field at an arbitrary finite collection of
projective points of a finite Galois extension. -/
theorem primeCorrectionExists_of_finiteGalois
    (hline : ∀ (σ : Gal(K/k)) a g, ∃ a' g', (L a').map σ.toRingHom = L a ∧
      σ.toRingHom ∘ covector a' g' = covector a g) :
    primeCorrectionExists L covector (algebraMap k K) := by
  classical
  intro T i hT
  let S : Finset (Fin 4 → K) := Finset.univ.biUnion fun σ : Gal(K/k) =>
    T.image (fun v => σ.toRingHom ∘ primeNormalize v)
  have hσ (σ : Gal(K/k)) {v : Fin 4 → K} (hv : v ∈ T) :
      σ.toRingHom ∘ primeNormalize v ∈ S :=
    Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  have hrepr (v : Fin 4 → K) (hv : v ∈ S) :
      ∃ (σ : Gal(K/k)) (u : Fin 4 → K), u ∈ T ∧ σ.toRingHom ∘ primeNormalize u = v := by
    obtain ⟨σ, _, hσ⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hσ
    exact ⟨σ, u, hu, he⟩
  have hS (v : Fin 4 → K) (hv : v ∈ S) :
      v ≠ 0 ∧ primeNormalize v = v ∧ primePointAllows L covector i v := by
    obtain ⟨σ, u, hu, rfl⟩ := hrepr v hv
    have hn := primeNormalize_ne_zero u (hT u hu).1
    refine ⟨?_, ?_, primePointAllows_map_equiv σ.toRingEquiv (hline σ)
      (primePointAllows_normalize (hT u hu).1 (hT u hu).2)⟩
    · intro he
      apply hn
      funext j
      apply σ.toRingHom.injective
      simpa only [Function.comp_apply, map_zero, Pi.zero_apply] using congrFun he j
    · rw [primeNormalize_map, primeNormalize_idem u (hT u hu).1]
  have hstable (σ : Gal(K/k)) (v : Fin 4 → K) (hv : v ∈ S) : σ.toRingHom ∘ v ∈ S := by
    obtain ⟨τ, u, hu, rfl⟩ := hrepr v hv
    exact hσ (σ * τ) hu
  let z : S → Fin 4 → K := Subtype.val
  refine ⟨Fintype.card α + Fintype.card S, fun D hD F hF => ?_⟩
  let c (r : S) := 1 - eval (z r) (MvPolynomial.map (algebraMap k K) F)
  choose w hw using fun r : S => primePointAllows_value (hS (z r) r.property).2.2 (c r)
  have hsep (r t : S) (hne : r ≠ t) : z r ∉ Submodule.span K {z t} :=
    primeNormalized_not_mem_span (hS _ r.property).1 (hS _ r.property).2.1
      (hS _ t.property).2.1 (fun he => hne (Subtype.ext he))
  have hpoint (σ : Gal(K/k)) (r : S) :
      ∃ r' : S, σ.toRingHom ∘ z r' = z r ∧ σ (w r' i) = w r i := by
    let r' : S := ⟨σ.symm.toRingHom ∘ z r, hstable σ.symm _ r.property⟩
    have hr : σ.toRingHom ∘ z r' = z r := by
      funext j
      exact σ.apply_symm_apply (z r j)
    refine ⟨r', hr, ?_⟩
    have hcoeff : MvPolynomial.map σ.toRingHom (MvPolynomial.map (algebraMap k K) F) =
        MvPolynomial.map (algebraMap k K) F := by
      rw [map_map]
      exact congrArg (fun f : k →+* K => MvPolynomial.map f F) (RingHom.ext σ.commutes)
    have he := map_eval σ.toRingHom (z r') (MvPolynomial.map (algebraMap k K) F)
    rw [hr, hcoeff] at he
    rw [(hw r').2.1, (hw r).2.1]
    change σ.toRingHom (1 - eval (z r') (MvPolynomial.map (algebraMap k K) F)) = c r
    rw [map_sub, map_one, he]
  obtain ⟨G, hG, hG₀, hGpoint, hGline⟩ := exists_primeForms_interpolant_descended
    L z w covector i hD (fun r => (hS _ r.property).1) hsep
    (fun a r g h => (hw r).2.2 a g h) hline hpoint
  refine ⟨G, hG, fun j hj => hG₀ j (fun r => (hw r).1 j hj), hGline, ?_⟩
  intro v hv
  let r : S := ⟨primeNormalize v, hσ (1 : Gal(K/k)) hv⟩
  have he : eval (primeNormalize v) (MvPolynomial.map (algebraMap k K) (F + G i)) = 1 := by
    change eval (z r) (MvPolynomial.map (algebraMap k K) (F + G i)) = 1
    rw [map_add, map_add, hGpoint, (hw r).2.1]
    simp [c]
  rw [primeNormalize_rescale v (hT v hv).1, ((hF.add (hG i)).map _).eval_smul,
    he, mul_one]
  exact pow_ne_zero D (primeProjectivePivot_ne_zero v (hT v hv).1)

end FiniteGalois

end HartshorneC
