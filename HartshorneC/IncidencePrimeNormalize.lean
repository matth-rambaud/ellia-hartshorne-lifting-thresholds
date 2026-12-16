module

public import HartshorneC.IncidencePrimeFourSteps
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace HartshorneC

variable {K E : Type} [Field K] [Field E]

/-- The first coordinate with nonzero value, with a default at the zero vector. -/
def primeProjectivePivot (v : Fin 4 → K) : Fin 4 := by
  classical
  let s := Finset.univ.filter (fun j => v j ≠ 0)
  exact if h : s.Nonempty then s.min' h else 0

theorem primeProjectivePivot_ne_zero (v : Fin 4 → K) (hv : v ≠ 0) :
    v (primeProjectivePivot v) ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun j => v j ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hv
    funext j
    change v j = 0
    by_contra hj
    exact h ⟨j, by simp [s, hj]⟩
  have h := Finset.min'_mem s hs
  simpa [primeProjectivePivot, s, hs] using h

theorem primeProjectivePivot_map (f : K →+* E) (v : Fin 4 → K) :
    primeProjectivePivot (f ∘ v) = primeProjectivePivot v := by
  classical
  have h : (Finset.univ.filter (fun j => f (v j) ≠ 0)) =
      Finset.univ.filter (fun j => v j ≠ 0) := by
    ext j
    simp [map_eq_zero_iff f f.injective]
  unfold primeProjectivePivot
  simp only [Function.comp_apply, h]

theorem primeProjectivePivot_smul (v : Fin 4 → K) {c : K} (hc : c ≠ 0) :
    primeProjectivePivot (c • v) = primeProjectivePivot v := by
  classical
  have h : (Finset.univ.filter (fun j => (c • v) j ≠ 0)) =
      Finset.univ.filter (fun j => v j ≠ 0) := by
    ext j
    simp [hc]
  unfold primeProjectivePivot
  rw [h]

/-- Projective representative with its first nonzero coordinate equal to one. -/
def primeNormalize (v : Fin 4 → K) : Fin 4 → K :=
  (v (primeProjectivePivot v))⁻¹ • v

theorem primeNormalize_rescale (v : Fin 4 → K) (hv : v ≠ 0) :
    v = v (primeProjectivePivot v) • primeNormalize v := by
  rw [primeNormalize, smul_smul, mul_inv_cancel₀ (primeProjectivePivot_ne_zero v hv), one_smul]

theorem primeNormalize_ne_zero (v : Fin 4 → K) (hv : v ≠ 0) :
    primeNormalize v ≠ 0 := by
  intro h
  have he := primeNormalize_rescale v hv
  rw [h, smul_zero] at he
  exact hv he

theorem primeNormalize_map (f : K →+* E) (v : Fin 4 → K) :
    primeNormalize (f ∘ v) = f ∘ primeNormalize v := by
  funext j
  simp only [primeNormalize, primeProjectivePivot_map, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]

theorem primeNormalize_smul (v : Fin 4 → K) {c : K} (hc : c ≠ 0) :
    primeNormalize (c • v) = primeNormalize v := by
  rw [primeNormalize, primeProjectivePivot_smul v hc, primeNormalize]
  rw [Pi.smul_apply, smul_eq_mul, mul_inv_rev, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]

theorem primeNormalize_idem (v : Fin 4 → K) (hv : v ≠ 0) :
    primeNormalize (primeNormalize v) = primeNormalize v :=
  primeNormalize_smul v (inv_ne_zero (primeProjectivePivot_ne_zero v hv))

theorem primeNormalized_not_mem_span {v w : Fin 4 → K}
    (hv : v ≠ 0) (hnv : primeNormalize v = v) (hnw : primeNormalize w = w) (hne : v ≠ w) :
    v ∉ Submodule.span K {w} := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have hc' : c ≠ 0 := fun h => hv (by simpa [h] using hc.symm)
  exact hne (by simpa only [hc, hnv, hnw] using primeNormalize_smul w hc')

end HartshorneC
