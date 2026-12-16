module

public import HartshorneC.IncidencePrimeDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

namespace HartshorneC

variable {K : Type} [Field K]

/-- The part of a polynomial-vector value space with all earlier coordinates zero. -/
def primeCoordinateSpace (V : Submodule K (Fin 4 → K)) (i : ℕ) :
    Submodule K (Fin 4 → K) where
  carrier := {w | w ∈ V ∧ ∀ j : Fin 4, (j : ℕ) < i → w j = 0}
  zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
  add_mem' hu hv := ⟨V.add_mem hu.1 hv.1, fun j hj => by
    rw [Pi.add_apply, hu.2 j hj, hv.2 j hj, add_zero]⟩
  smul_mem' a _ hu := ⟨V.smul_mem a hu.1, fun j hj => by
    rw [Pi.smul_apply, hu.2 j hj, smul_zero]⟩

@[simp] theorem mem_primeCoordinateSpace (V : Submodule K (Fin 4 → K))
    (i : ℕ) (w : Fin 4 → K) :
    w ∈ primeCoordinateSpace V i ↔ w ∈ V ∧ ∀ j : Fin 4, (j : ℕ) < i → w j = 0 := Iff.rfl

theorem primeCoordinateSpace_succ_le (V : Submodule K (Fin 4 → K)) (i : Fin 4) :
    primeCoordinateSpace V ((i : ℕ) + 1) ≤ primeCoordinateSpace V i := by
  rintro w ⟨hw, h⟩
  exact ⟨hw, fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

@[simp] theorem primeCoordinateSpace_zero (V : Submodule K (Fin 4 → K)) :
    primeCoordinateSpace V 0 = V := by
  ext w
  simp

@[simp] theorem primeCoordinateSpace_four (V : Submodule K (Fin 4 → K)) :
    primeCoordinateSpace V 4 = ⊥ := by
  ext w
  simp only [mem_primeCoordinateSpace, Submodule.mem_bot]
  exact ⟨fun h => funext (fun j => h.2 j j.isLt), fun h => h ▸ ⟨V.zero_mem, fun _ _ => rfl⟩⟩

/-- A pivot is a coordinate that can be changed while fixing the earlier ones. -/
def primeCoordinatePivot (V : Submodule K (Fin 4 → K)) (i : Fin 4) : Prop :=
  ∃ w ∈ primeCoordinateSpace V i, w i ≠ 0

theorem primeCoordinateSpace_succ_of_not_pivot (V : Submodule K (Fin 4 → K)) (i : Fin 4)
    (h : ¬ primeCoordinatePivot V i) :
    primeCoordinateSpace V ((i : ℕ) + 1) = primeCoordinateSpace V i := by
  refine le_antisymm (primeCoordinateSpace_succ_le V i) ?_
  intro w hw
  refine ⟨hw.1, fun j hj => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
  · exact hw.2 j hlt
  · have hh : j = i := Fin.ext he
    subst j
    exact by_contra (fun hn => h ⟨w, hw, hn⟩)

theorem primeCoordinateSpace_finrank_le_succ (V : Submodule K (Fin 4 → K)) (i : Fin 4) :
    Module.finrank K (primeCoordinateSpace V i) ≤
      Module.finrank K (primeCoordinateSpace V ((i : ℕ) + 1)) + 1 := by
  let W := primeCoordinateSpace V i
  let f : W →ₗ[K] K := (LinearMap.proj i).comp W.subtype
  have hker : f.ker.map W.subtype = primeCoordinateSpace V ((i : ℕ) + 1) := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.property.1, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
      · exact u.property.2 j hlt
      · have hh : j = i := Fin.ext he
        subst j
        exact hu
    · intro hw
      let u : W := ⟨w, primeCoordinateSpace_succ_le V i hw⟩
      exact ⟨u, hw.2 i (Nat.lt_succ_self _), rfl⟩
  have hn := f.finrank_range_add_finrank_ker
  have hrf : Module.finrank K f.range ≤ 1 := by simpa using f.range.finrank_le
  rw [← Submodule.finrank_map_subtype_eq W, hker] at hn
  change Module.finrank K W ≤ _
  omega

theorem primeCoordinatePivot_value (V : Submodule K (Fin 4 → K)) (i : Fin 4)
    (h : primeCoordinatePivot V i) (x : K) :
    ∃ w ∈ primeCoordinateSpace V i, w i = x := by
  obtain ⟨w, hw, hn⟩ := h
  have he : x * (w i)⁻¹ * w i = x := by rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]
  exact ⟨(x * (w i)⁻¹) • w, (primeCoordinateSpace V i).smul_mem _ hw, he⟩

end HartshorneC
