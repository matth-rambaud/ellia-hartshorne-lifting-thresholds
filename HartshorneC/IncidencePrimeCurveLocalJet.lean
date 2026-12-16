module

public import StacksFrontier.RingTheory.Kaehler.LocalCotangentSpace
public import Mathlib.Algebra.CharP.Basic

@[expose] public noncomputable section

open TensorProduct IsLocalRing
open scoped TensorProduct

namespace HartshorneC

namespace PrimeCurveLocalJet

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A]

/-- The value and relative differential of a local equation at its point. -/
abbrev Target := ResidueField A × (ResidueField A ⊗[A] Ω[A⁄R])

def differential : A →+ (ResidueField A ⊗[A] Ω[A⁄R]) :=
  ((TensorProduct.mk A (ResidueField A) Ω[A⁄R]) (1 : ResidueField A)).toAddMonoidHom.comp
    (KaehlerDifferential.D R A).toAddMonoidHom

def jet : A →+ Target R A :=
  (residue A).toAddMonoidHom.prod (differential R A)

theorem differential_apply (a : A) :
    differential R A a = (1 : ResidueField A) ⊗ₜ[A] KaehlerDifferential.D R A a := rfl

theorem jet_apply (a : A) :
    jet R A a = (residue A a, (1 : ResidueField A) ⊗ₜ[A] KaehlerDifferential.D R A a) := rfl

theorem differential_mul (a b : A) :
    differential R A (a * b) =
      residue A a • differential R A b + residue A b • differential R A a := by
  simp only [differential_apply, Derivation.leibniz, tmul_add]
  congr 1 <;> rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']
  all_goals rfl

theorem differential_pow_char (p : ℕ) [CharP A p] (a : A) :
    differential R A (a ^ p) = 0 := by
  rw [differential_apply, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A,
    show (p : A) = 0 from CharP.cast_eq_zero A p, zero_smul, tmul_zero]

theorem jet_pow_mul (p : ℕ) [CharP A p] (a b : A) :
    jet R A (a ^ p * b) = residue A a ^ p • jet R A b := by
  apply Prod.ext
  · simp [jet_apply]
  · change differential R A (a ^ p * b) = residue A a ^ p • differential R A b
    rw [differential_mul, differential_pow_char, smul_zero, add_zero, map_pow]

/-- Changing a local equation by a factor (u) acts linearly on first jets. -/
def jetMul (u : A) : Target R A →ₗ[ResidueField A] Target R A where
  toFun z := (residue A u * z.1, residue A u • z.2 + z.1 • differential R A u)
  map_add' z z' := by
    apply Prod.ext
    · exact mul_add _ _ _
    · change _ = _ + _
      simp only [Prod.fst_add, Prod.snd_add, smul_add, add_smul]
      abel
  map_smul' b z := by
    apply Prod.ext
    · change _ * (b * _) = b * (_ * _)
      exact mul_left_comm _ _ _
    · change residue A u • (b • z.2) + (b * z.1) • differential R A u =
        b • (residue A u • z.2 + z.1 • differential R A u)
      rw [smul_add, smul_smul, smul_smul, smul_smul, mul_comm b (residue A u)]

theorem jet_mul (u a : A) : jet R A (u * a) = jetMul R A u (jet R A a) := by
  apply Prod.ext
  · exact map_mul (residue A) u a
  · exact differential_mul R A u a

theorem jetMul_injective_of_isUnit {u : A} (hu : IsUnit u) :
    Function.Injective (jetMul R A u) := by
  have hr : residue A u ≠ 0 := (hu.map (residue A)).ne_zero
  intro z z' h
  have h₁ : z.1 = z'.1 :=
    mul_left_cancel₀ hr (show residue A u * z.1 = residue A u * z'.1 from congrArg Prod.fst h)
  have h₂ : residue A u • z.2 + z.1 • differential R A u =
      residue A u • z'.2 + z'.1 • differential R A u := congrArg Prod.snd h
  rw [h₁] at h₂
  have he := congrArg (fun w : ResidueField A ⊗[A] Ω[A⁄R] => (residue A u)⁻¹ • w)
    (add_right_cancel h₂)
  simp only [smul_smul, inv_mul_cancel₀ hr, one_smul] at he
  exact Prod.ext h₁ he

/-- For two changes of frame, a (p)-th-power transition contributes only
a change of scale. The effect of the remaining frame factor is shared by
sections in all (p)-multiple degrees. -/
theorem jet_mul_pow_mul (p n : ℕ) [CharP A p] (u v a : A) :
    jet R A ((v ^ n) ^ p * (u * a)) =
      residue A (v ^ n) ^ p • jetMul R A u (jet R A a) := by
  rw [jet_pow_mul, jet_mul]

variable [IsLocalRing R] [IsLocalHom (algebraMap R A)]

theorem jet_eq_zero_of_mem_maximalIdeal_sq {a : A} (h : a ∈ maximalIdeal A ^ 2) :
    jet R A a = 0 := by
  have ha : a ∈ maximalIdeal A := Ideal.pow_le_self two_ne_zero h
  refine Prod.ext ?_ ?_
  · change residue A a = 0
    rwa [← RingHom.mem_ker, ker_residue]
  · have hker := KaehlerDifferential.comap_le_ker_maximalIdealToTensorKaehler R A
    have hmem : (⟨a, ha⟩ : maximalIdeal A) ∈
        Submodule.comap (maximalIdeal A).subtype
          ((maximalIdeal R).map (algebraMap R A) + maximalIdeal A ^ 2) :=
      (show maximalIdeal A ^ 2 ≤ _ from le_sup_right) h
    exact hker hmem

variable [Algebra.IsSeparable (ResidueField R) (ResidueField A)]

/-- At a separable point, the value and the differential can be prescribed
independently in the stalk. -/
theorem jet_surjective : Function.Surjective (jet R A) := by
  rintro ⟨v, w⟩
  obtain ⟨a, ha⟩ := residue_surjective (R := A) v
  obtain ⟨t, ht⟩ := (KaehlerDifferential.bijective_relativeCotangentSpaceToTensorKaehler
    R A).2 (w - differential R A a)
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  have hb : residue A (b : A) = 0 := by
    rw [← RingHom.mem_ker, ker_residue]
    exact b.property
  have hd : differential R A (b : A) = w - differential R A a := ht
  refine ⟨a + b, Prod.ext ?_ ?_⟩
  · change residue A (a + b) = v
    rw [map_add, hb, add_zero, ha]
  · change differential R A (a + b) = w
    rw [map_add, hd, add_sub_cancel]

/-- Over a field (or a local base with zero maximal ideal), the kernel
of the jet is exactly the square of the maximal ideal of the point. -/
theorem jet_eq_zero_iff (hR : maximalIdeal R = ⊥) (a : A) :
    jet R A a = 0 ↔ a ∈ maximalIdeal A ^ 2 := by
  constructor
  · intro h
    have hv : residue A a = 0 := congrArg Prod.fst h
    have ha : a ∈ maximalIdeal A := by
      rwa [← ker_residue, RingHom.mem_ker]
    have hd : (1 : ResidueField A) ⊗ₜ[A] KaehlerDifferential.D R A a = 0 :=
      congrArg Prod.snd h
    simpa [hR] using
      KaehlerDifferential.mem_map_maximalIdeal_add_sq_of_tmul_D_eq_zero R A ha hd
  · exact jet_eq_zero_of_mem_maximalIdeal_sq R A

end PrimeCurveLocalJet

end HartshorneC
