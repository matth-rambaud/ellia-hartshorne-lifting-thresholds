module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open IsLocalRing

namespace HartshorneC

/-- Applying a derivation to the third power of a local ideal lands in its
square. Thus the first jet of a derivative depends only on the second jet
of the original function. -/
theorem derivation_mem_ideal_sq_of_mem_cube
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (m : Ideal A) {v : A} (hv : v ∈ m ^ 3) : D v ∈ m ^ 2 := by
  have h2 : ∀ {w : A}, w ∈ m ^ 2 → D w ∈ m := by
    intro w hw
    rw [pow_two] at hw
    refine Submodule.mul_induction_on hw (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [D.leibniz]
      exact Ideal.add_mem _ (m.mul_mem_right _ ha) (m.mul_mem_right _ hb)
    · rw [map_add]
      exact m.add_mem hx hy
  rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2] at hv
  refine Submodule.mul_induction_on hv (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [D.leibniz]
    refine Ideal.add_mem _ ((m ^ 2).mul_mem_right _ ha) ?_
    exact pow_two m ▸ Ideal.mul_mem_mul hb (h2 ha)
  · rw [map_add]
    exact (m ^ 2).add_mem hx hy

/-- If a function vanishing at a point has invertible derivative, arbitrary
first jets of the derivative are obtained from quadratic corrections.
The correction subtracts a multiple of the square of that function. -/
theorem exists_derivative_congruent_mod_ideal_sq
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (m : Ideal A) (h2 : IsUnit (2 : A))
    (u : A) (hu : u ∈ m) (hDu : IsUnit (D u)) (w : A) :
    ∃ v : A, D v - w ∈ m ^ 2 := by
  obtain ⟨e, he⟩ := hDu
  obtain ⟨τ, hτ⟩ := h2
  let a := (↑e⁻¹ : A) * w
  let b := (↑((τ * e)⁻¹) : A) * D a
  have hwa : D u * a = w := by
    dsimp [a]
    rw [← he, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hwb : 2 * D u * b = D a := by
    dsimp only [b]
    rw [← he, ← hτ, ← Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  have hu2 : D (u ^ 2) = 2 * u * D u := by
    rw [pow_two, D.leibniz]
    change u * D u + u * D u = _
    ring
  refine ⟨u * a - u ^ 2 * b, ?_⟩
  have hcalc : D (u * a - u ^ 2 * b) - w = -(u ^ 2 * D b) := by
    rw [map_sub, D.leibniz u a, D.leibniz (u ^ 2) b, hu2]
    change u * D a + a * D u - (u ^ 2 * D b + b * (2 * u * D u)) - w = _
    calc
      _ = (D u * a - w) + u * (D a - 2 * D u * b) - u ^ 2 * D b := by ring
      _ = _ := by rw [hwa, hwb, sub_self, sub_self, mul_zero, add_zero, zero_sub]
  rw [hcalc]
  exact (m ^ 2).neg_mem ((m ^ 2).mul_mem_right _ (by simpa only [pow_two] using Ideal.mul_mem_mul hu hu))

/-- When the relative cotangent module is free of rank one, the
derivatives of functions span the local ring in a frame. If the base
ring maps onto the point's residue field, one such function may be
chosen to vanish at the point. -/
theorem exists_parameter_with_unit_derivative
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A]
    (e : Ω[A⁄R] ≃ₗ[A] A)
    (hres : Function.Surjective fun r : R => residue A (algebraMap R A r)) :
    ∃ u : A, u ∈ maximalIdeal A ∧ IsUnit (e (KaehlerDifferential.D R A u)) := by
  let d : Derivation R A A := e.toLinearMap.compDer (KaehlerDifferential.D R A)
  have he (a : A) : d a = e (KaehlerDifferential.D R A a) := rfl
  have hspan : Submodule.span A (Set.range d) = ⊤ := by
    change Submodule.span A (Set.range (e.toLinearMap ∘ KaehlerDifferential.D R A)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, KaehlerDifferential.span_range_derivation,
      Submodule.map_top, LinearEquiv.range]
  have hunit : ∃ a : A, IsUnit (d a) := by
    by_contra! h
    have hle : Submodule.span A (Set.range d) ≤ maximalIdeal A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact mem_nonunits_iff.mpr (h a)
    rw [hspan] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp hle)
  obtain ⟨a, ha⟩ := hunit
  obtain ⟨r, hr⟩ := hres (residue A a)
  change residue A (algebraMap R A r) = residue A a at hr
  refine ⟨a - algebraMap R A r, ?_, ?_⟩
  · rw [← ker_residue, RingHom.mem_ker, map_sub, hr, sub_self]
  · rw [← he, map_sub, Derivation.map_algebraMap, sub_zero]
    exact ha

#print axioms exists_parameter_with_unit_derivative
#print axioms derivation_mem_ideal_sq_of_mem_cube
#print axioms exists_derivative_congruent_mod_ideal_sq

end HartshorneC
