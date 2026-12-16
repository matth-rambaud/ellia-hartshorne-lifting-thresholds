module

public import HartshorneC.DivisorWittCarry
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

namespace HartshorneC.WittCurve

/-- The repeated scalar-two complex stays exact after tensoring an exact
base scalar-two complex with a flat module. -/
theorem exact_double_smul_of_flat {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M] [Module.Flat B M]
    (hbase : Function.Exact (LinearMap.lsmul B B (2 : B)) (LinearMap.lsmul B B (2 : B)))
    (x : M) : (2 : B) • x = 0 ↔ ∃ y : M, (2 : B) • y = x := by
  let f := LinearMap.lsmul B B (2 : B)
  have ht := Module.Flat.rTensor_exact M hbase
  have hmap : f.rTensor M = LinearMap.lsmul B (TensorProduct B B M) (2 : B) := by
    ext m
    simp [f, TensorProduct.smul_tmul']
  change Function.Exact (f.rTensor M) (f.rTensor M) at ht
  rw [hmap] at ht
  let e := TensorProduct.lid B M
  constructor
  · intro hx
    have hx' : (2 : B) • e.symm x = 0 := by rw [← map_smul, hx, map_zero]
    obtain ⟨y, hy⟩ := (ht (e.symm x)).mp hx'
    exact ⟨e y, by simpa using congrArg e hy⟩
  · rintro ⟨y, rfl⟩
    have he : (2 : B) • ((2 : B) • e.symm y) = 0 :=
      (ht ((2 : B) • e.symm y)).mpr ⟨e.symm y, rfl⟩
    simpa using congrArg e he

/-- The local carry hypotheses follow from flatness and from the principal
reduction kernel once the base scalar-two complex is exact. -/
theorem exact_reduction_by_two_of_flat {B A R : Type*} [CommRing B] [CommRing A] [CommRing R]
    [Algebra B A] [Module.Flat B A] (red : A →+* R)
    (hbase : Function.Exact (LinearMap.lsmul B B (2 : B)) (LinearMap.lsmul B B (2 : B)))
    (hker : RingHom.ker red = Ideal.span ({2} : Set A)) : ExactReductionByTwo red := by
  have hk (x : A) : red x = 0 ↔ ∃ y : A, x = 2 * y := by
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton, dvd_def]
  refine ⟨hk, ?_⟩
  intro x y
  calc
    (2 : A) * x = 2 * y ↔ (2 : A) * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]
    _ ↔ ∃ z : A, (2 : A) * z = x - y := by
      simpa only [Algebra.smul_def, map_ofNat] using exact_double_smul_of_flat hbase (x - y)
    _ ↔ red (x - y) = 0 := by rw [hk]; exact exists_congr fun _ => eq_comm
    _ ↔ red x = red y := by rw [map_sub, sub_eq_zero]

/-- The scalar-two complex for the concrete prime-field Witt base. -/
theorem exact_double_zmod_four : Function.Exact
    (LinearMap.lsmul (ZMod 4) (ZMod 4) (2 : ZMod 4))
    (LinearMap.lsmul (ZMod 4) (ZMod 4) (2 : ZMod 4)) := by
  change ∀ x : ZMod 4, (2 : ZMod 4) * x = 0 ↔ ∃ y : ZMod 4, 2 * y = x
  decide

/-- The actual map from the integers modulo four to the prime field has the
exact reduction-by-two properties used in the carry calculation. -/
theorem exact_reduction_zmod_four :
    ExactReductionByTwo (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) := by
  apply exact_reduction_by_two_of_flat (B := ZMod 4) _ exact_double_zmod_four
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, dvd_def]
  change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 0 ↔ ∃ y : ZMod 4, x = 2 * y
  exact (by decide +kernel : ∀ x : ZMod 4,
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 0 ↔ ∃ y : ZMod 4, x = 2 * y) x

#print axioms exact_reduction_by_two_of_flat
#print axioms exact_reduction_zmod_four

end HartshorneC.WittCurve
