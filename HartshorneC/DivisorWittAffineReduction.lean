module

public import HartshorneC.DivisorWittTruncated
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningMorphism.AffineChart
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The exact reduction used in the carry calculation is the actual
restriction of regular functions to the Cartesian special fibre of a flat
first Witt lift on an affine chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HartshorneC.WittCurve

universe u

variable {k : Type u} [CommRing k] [CharP k 2] [PerfectRing k 2]

/-- The kernel of the actual Witt-vector residue map is the ideal `(2)`. -/
theorem wittTwoReduction_ker :
    RingHom.ker (wittTwoReduction k) = Ideal.span ({2} : Set (TruncatedWittVector 2 2 k)) := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, dvd_def]
  exact (exact_reduction_truncated_witt k).kernel_eq_doubles x

/-- A flat scheme over `W₂(k)` has the required exact reduction on each
ambient affine open of its Cartesian special fibre. The map is surjective,
so the roots and frame coefficients on the fibre can be lifted there. -/
theorem exact_reduction_on_affine_witt_fibre
    {Y X : Scheme.{u}} {p : Y ⟶ Spec (.of (TruncatedWittVector 2 2 k))} [Flat p]
    {p₀ : X ⟶ Spec (.of k)} {i : X ⟶ Y}
    (h : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    (U : Y.Opens) (hU : IsAffineOpen U) :
    ExactReductionByTwo (i.app U).hom ∧ Function.Surjective (i.app U).hom := by
  let B := TruncatedWittVector 2 2 k
  let red := wittTwoReduction k
  let f := Spec.map (CommRingCat.ofHom red)
  let eB := (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv
  let ek := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have hn (x : Γ(Spec (.of B), ⊤)) : ek (f.appTop x) = red (eB x) :=
    congrArg (fun m : Γ(Spec (.of B), ⊤) ⟶ CommRingCat.of k => m x)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom red))
  have hs : Function.Surjective f.appTop.hom := by
    intro y
    obtain ⟨x, hx⟩ := wittTwoReduction_surjective k (ek y)
    exact ⟨eB.symm x, ek.injective (by rwa [hn, eB.apply_symm_apply])⟩
  have hker : RingHom.ker f.appTop.hom = Ideal.span ({2} : Set Γ(Spec (.of B), ⊤)) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, dvd_def]
    have he : f.appTop x = 0 ↔ red (eB x) = 0 := by
      rw [← hn, ← map_zero ek, ek.injective.eq_iff]
    rw [he, (exact_reduction_truncated_witt k).kernel_eq_doubles]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨eB.symm a, by simpa only [map_mul, map_ofNat, RingEquiv.symm_apply_apply] using congrArg eB.symm ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨eB a, by simpa only [map_mul, map_ofNat] using congrArg eB ha⟩
  have ha : (⊤ : (Spec (.of k)).Opens) ≤ f ⁻¹ᵁ (⊤ : (Spec (.of B)).Opens) := by simp
  have hb : U ≤ p ⁻¹ᵁ (⊤ : (Spec (.of B)).Opens) := by simp
  have hc : i ⁻¹ᵁ U = i ⁻¹ᵁ U ⊓ p₀ ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) := by simp
  have hsquare := (isIso_pushoutSection_iff h ha hb hc).mp
    (isIso_pushoutSection_of_isAffineOpen h ha hb hc (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have hfapp : f.appLE ⊤ ⊤ ha = f.appTop := f.appLE_eq_app
  change IsPushout (p.appLE ⊤ U hb) (f.appLE ⊤ ⊤ ha) (i.appLE U _ le_rfl) _ at hsquare
  rw [hfapp, Scheme.Hom.appLE_eq_app i] at hsquare
  have hUker : RingHom.ker (i.app U).hom = Ideal.span ({2} : Set Γ(Y, U)) := by
    rw [CommRingCat.ker_eq_map_of_isPushout_of_surjective _ _ _ _ hsquare hs,
      hker, Ideal.map_span, Set.image_singleton, map_ofNat]
  let c : B →+* Γ(Y, U) := (p.appLE ⊤ U hb).hom.comp eB.symm.toRingHom
  let : Algebra B Γ(Y, U) := c.toAlgebra
  have : Module.Flat B Γ(Y, U) := RingHom.flat_algebraMap_iff.mp (by
    change c.Flat
    exact (RingHom.Flat.of_bijective eB.symm.bijective).comp (p.flat_appLE (isAffineOpen_top _) hU hb))
  have hclosed : IsClosedImmersion i := MorphismProperty.IsStableUnderBaseChange.of_isPullback h.flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom red) (wittTwoReduction_surjective k))
  refine ⟨exact_reduction_by_two_of_flat (B := B) (i.app U).hom ?_ hUker, i.app_surjective U hU⟩
  exact exact_double_truncated_witt k

#print axioms exact_reduction_on_affine_witt_fibre

end HartshorneC.WittCurve
