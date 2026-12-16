module

public import HartshorneC.DivisorWittCarry

/-! First-order changes to homomorphisms into a flat first Witt lift.
The ideal of multiples of two carries the additive group of the residue
ring, with the scalar action through reduction. -/

@[expose] public noncomputable section

namespace HartshorneC.WittCurve

variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
variable {red : A →+* R} (hred : ExactReductionByTwo red) (hs : Function.Surjective red)

/-- Multiplication by two of any lift of a residue. -/
def twiceLift : R →+ A where
  toFun r := 2 * (hs r).choose
  map_zero' := by
    simpa only [mul_zero] using (hred.double_eq_iff (hs 0).choose 0).mpr
      ((hs 0).choose_spec.trans (map_zero red).symm)
  map_add' r s := by
    rw [← mul_add]
    apply (hred.double_eq_iff _ _).mpr
    rw [map_add, (hs r).choose_spec, (hs s).choose_spec, (hs (r + s)).choose_spec]

theorem twiceLift_apply_reduce (a : A) : twiceLift hred hs (red a) = 2 * a :=
  (hred.double_eq_iff _ _).mpr (hs (red a)).choose_spec

theorem twiceLift_injective : Function.Injective (twiceLift hred hs) := by
  intro r s h
  have he := (hred.double_eq_iff (hs r).choose (hs s).choose).mp h
  rw [(hs r).choose_spec, (hs s).choose_spec] at he
  exact he

@[simp] theorem reduce_twiceLift (r : R) : red (twiceLift hred hs r) = 0 :=
  (hred.kernel_eq_doubles _).mpr ⟨(hs r).choose, rfl⟩

theorem twiceLift_mul (a : A) (r : R) :
    twiceLift hred hs (red a * r) = a * twiceLift hred hs r := by
  obtain ⟨b, rfl⟩ := hs r
  rw [← map_mul, twiceLift_apply_reduce, twiceLift_apply_reduce, mul_left_comm]

theorem twiceLift_mul_twiceLift (r s : R) : twiceLift hred hs r * twiceLift hred hs s = 0 := by
  rw [← twiceLift_mul, reduce_twiceLift, zero_mul, map_zero]

variable (φ : B →+* A)

/-- A derivation along the special fibre changes a lifted ring map by
twice the derivation. -/
def perturbRingHom (d : B →+ R) (h1 : d 1 = 0)
    (hd : ∀ x y, d (x * y) = red (φ x) * d y + red (φ y) * d x) : B →+* A where
  toFun x := φ x + twiceLift hred hs (d x)
  map_zero' := by simp
  map_one' := by simp [h1]
  map_add' x y := by simp only [map_add]; abel
  map_mul' x y := by
    rw [hd, map_add, twiceLift_mul, twiceLift_mul, map_mul, add_mul, mul_add, mul_add,
      twiceLift_mul_twiceLift, add_zero, mul_comm (twiceLift hred hs (d x))]
    abel

@[simp] theorem reduce_perturbRingHom (d : B →+ R) (h1 hd) (x : B) :
    red (perturbRingHom hred hs φ d h1 hd x) = red (φ x) := by
  change red (φ x + twiceLift hred hs (d x)) = _
  rw [map_add, reduce_twiceLift, add_zero]

/-- If the divided difference of two lifted maps vanishes on the kernel of
their common reduction, the two lifted images have the same ideal. -/
theorem ker_eq_of_divided_difference_vanishes (ψ : B →+* A) (d : B →+ R)
    (hdiv : ∀ x, φ x - ψ x = twiceLift hred hs (d x))
    (hredMap : ∀ x, red (φ x) = red (ψ x)) (h : ∀ x, red (φ x) = 0 → d x = 0) :
    RingHom.ker φ = RingHom.ker ψ := by
  ext x
  simp only [RingHom.mem_ker]
  constructor
  · intro hx
    have hh := hdiv x
    rw [h x (by rw [hx, map_zero]), map_zero, sub_eq_zero, hx] at hh
    exact hh.symm
  · intro hx
    have hh := hdiv x
    rw [h x (by rw [hredMap, hx, map_zero]), map_zero, sub_eq_zero, hx] at hh
    exact hh

/-- Two lifts with the same reduction differ by twice a unique derivation
along their common reduction. -/
theorem exists_divided_map_difference (ψ : B →+* A)
    (he : ∀ x, red (φ x) = red (ψ x)) :
    ∃! d : B →+ R,
      (∀ x, φ x - ψ x = twiceLift hred hs (d x)) ∧ d 1 = 0 ∧
        ∀ x y, d (x * y) = red (φ x) * d y + red (φ y) * d x := by
  have hd (x : B) : ∃ r : R, φ x - ψ x = twiceLift hred hs r := by
    obtain ⟨a, ha⟩ := (hred.kernel_eq_doubles (φ x - ψ x)).mp (by simp [he x])
    exact ⟨red a, ha.trans (twiceLift_apply_reduce hred hs a).symm⟩
  choose d hd using hd
  let dAdd : B →+ R :=
    { toFun := d
      map_zero' := by
        apply twiceLift_injective hred hs
        rw [← hd 0, map_zero, map_zero, map_zero, sub_self]
      map_add' := fun x y => by
        apply twiceLift_injective hred hs
        rw [map_add, ← hd, ← hd, ← hd, map_add, map_add]
        abel }
  have h1 : dAdd 1 = 0 := by
    apply twiceLift_injective hred hs
    change twiceLift hred hs (d 1) = _
    rw [← hd 1, map_one, map_one, sub_self, map_zero]
  have hprod (x y : B) : dAdd (x * y) = red (φ x) * dAdd y + red (φ y) * dAdd x := by
    apply twiceLift_injective hred hs
    change twiceLift hred hs (d (x * y)) = twiceLift hred hs (red (φ x) * d y + red (φ y) * d x)
    rw [← hd, map_add, he y, twiceLift_mul, twiceLift_mul, ← hd, ← hd, map_mul, map_mul]
    ring
  refine ⟨dAdd, ⟨hd, h1, hprod⟩, fun δ hδ => ?_⟩
  ext x
  exact twiceLift_injective hred hs ((hδ.1 x).symm.trans (hd x))

include hred in
/-- A ring map whose reduction is surjective is surjective onto a first
Witt lift when the source reduction hits the same coefficient ring. -/
theorem surjective_of_surjective_reduced (hφ : Function.Surjective (red.comp φ)) :
    Function.Surjective φ := by
  intro a
  obtain ⟨b, hb⟩ := hφ (red a)
  obtain ⟨u, hu⟩ := (hred.kernel_eq_doubles (a - φ b)).mp (by
    simp only [map_sub]
    rw [show red (φ b) = red a from hb, sub_self])
  obtain ⟨c, hc⟩ := hφ (red u)
  have he : 2 * φ c = 2 * u := (hred.double_eq_iff _ _).mpr hc
  refine ⟨b + 2 * c, ?_⟩
  rw [map_add, map_mul, map_ofNat, he]
  exact (sub_eq_iff_eq_add'.mp hu).symm

/-- Dividing the actual difference of two projective coordinate ratios by
two gives the affine formula for the tangent Euler map. -/
theorem ratio_difference_eq_twiceLift (x y : A) (u v : Aˣ) (δx δu : R)
    (hx : x - y = twiceLift hred hs δx)
    (hu : (u : A) - (v : A) = twiceLift hred hs δu) :
    x * ↑u⁻¹ - y * ↑v⁻¹ = twiceLift hred hs
      (red ↑u⁻¹ * (δx - red (y * ↑v⁻¹) * δu)) := by
  rw [twiceLift_mul, map_sub, twiceLift_mul, ← hx, ← hu]
  have huu : (↑u⁻¹ : A) * ↑u = 1 := u.inv_mul
  have hvv : (↑v⁻¹ : A) * ↑v = 1 := v.inv_mul
  linear_combination y * ↑v⁻¹ * huu - (↑u⁻¹ : A) * y * hvv

#print axioms exists_divided_map_difference
#print axioms ker_eq_of_divided_difference_vanishes
#print axioms surjective_of_surjective_reduced
#print axioms ratio_difference_eq_twiceLift

section ImageReduction

variable {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀]

/-- The ideal of a lifted closed image reduces to the ideal of the special
image, for a commuting square of exact first Witt reductions. -/
theorem map_ker_eq_ker_of_exact_reductions (f : A →+* B) (f₀ : A₀ →+* B₀)
    (rA : A →+* A₀) (rB : B →+* B₀)
    (hA : ExactReductionByTwo rA) (hB : ExactReductionByTwo rB)
    (hsA : Function.Surjective rA) (hf : Function.Surjective f)
    (hcomp : ∀ a, rB (f a) = f₀ (rA a)) :
    (RingHom.ker f).map rA = RingHom.ker f₀ := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro a ha
    change f₀ (rA a) = 0
    rw [← hcomp, show f a = 0 from ha, map_zero]
  · intro a ha
    obtain ⟨x, hx⟩ := hsA a
    obtain ⟨y, hy⟩ := (hB.kernel_eq_doubles (f x)).mp (by rwa [hcomp, hx])
    obtain ⟨z, hz⟩ := hf y
    have hmem : x - 2 * z ∈ RingHom.ker f := by
      change f (x - 2 * z) = 0
      rw [map_sub, map_mul, map_ofNat, hy, hz, sub_self]
    have he : rA (2 * z) = 0 := (hA.kernel_eq_doubles _).mpr ⟨z, rfl⟩
    have hr := Ideal.mem_map_of_mem rA hmem
    rwa [map_sub, he, sub_zero, hx] at hr

#print axioms map_ker_eq_ker_of_exact_reductions

end ImageReduction

end HartshorneC.WittCurve
