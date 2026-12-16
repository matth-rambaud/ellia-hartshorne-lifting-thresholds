module

public import HartshorneC.PinchGlueCartier

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors

namespace HartshorneC

/-- The transition homomorphism from a longer to a shorter truncation. -/
def truncToTrunc {R : Type} [CommRing R] (π : R) {m n : ℕ} (hmn : m ≤ n) :
    Trunc π n →+* Trunc π m :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π hmn))

@[simp]
theorem truncToTrunc_map {R : Type} [CommRing R] (π : R) {m n : ℕ} (hmn : m ≤ n)
    (x : R) : truncToTrunc π hmn (truncMap π n x) = truncMap π m x :=
  Ideal.Quotient.factor_mk _ x

theorem truncToTrunc_surjective {R : Type} [CommRing R] (π : R) {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (truncToTrunc π hmn) := by
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨truncMap π n y, truncToTrunc_map π hmn y⟩

theorem truncRed_comp_truncToTrunc {R K : Type} [CommRing R] [Field K]
    (red : R →+* K) {π : R} (hπ : red π = 0) {m n : ℕ} (hmn : m ≤ n) (hm : 0 < m) :
    (truncRed red hπ hm).comp (truncToTrunc π hmn) = truncRed red hπ (hm.trans_le hmn) := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change truncRed red hπ hm (truncToTrunc π hmn (truncMap π n y)) =
    truncRed red hπ (hm.trans_le hmn) (truncMap π n y)
  rw [truncToTrunc_map, truncRed_map, truncRed_map]

/-- The image of the uniformizing parameter in the ring of an open chart. -/
abbrev truncChartParameter {R : Type} [CommRing R] {π : R} {n : ℕ} {T : Scheme}
    (p : T ⟶ Spec (.of (Trunc π n))) (W : T.Opens) : Γ(T, W) :=
  (p.appLE ⊤ W (by simp)).hom ((Scheme.ΓSpecIso (.of (Trunc π n))).inv.hom (truncMap π n π))

set_option backward.isDefEq.respectTransparency.types false in
/-- The required parameter power vanishes on every open of the
base-changed scheme over the shorter truncation. -/
theorem truncChartParameter_pow_pullback_eq_zero {R : Type} [CommRing R] {π : R} {m n : ℕ}
    (hmn : m ≤ n) {T X : Scheme} {p : T ⟶ Spec (.of (Trunc π n))}
    {p' : X ⟶ Spec (.of (Trunc π m))} {v : X ⟶ T}
    (hv : v ≫ p = p' ≫ Spec.map (CommRingCat.ofHom (truncToTrunc π hmn))) (W : T.Opens) :
    (v.app W).hom (truncChartParameter p W ^ m) = 0 := by
  have he :
      p.appLE ⊤ W (by simp) ≫ v.app W =
        (Spec.map (CommRingCat.ofHom (truncToTrunc π hmn))).appTop ≫
          p'.appLE ⊤ (v ⁻¹ᵁ W) (by simp) := by
    rw [v.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, hv, Scheme.Hom.comp_appLE]
    rfl
  rw [truncChartParameter, ← map_pow, ← map_pow, ← CommRingCat.comp_apply, he,
    ← CommRingCat.comp_apply, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  change (p'.appLE ⊤ (v ⁻¹ᵁ W) (by simp)).hom
    ((Scheme.ΓSpecIso (.of (Trunc π m))).inv.hom
      (truncToTrunc π hmn (truncMap π n π ^ m))) = 0
  have hz : truncMap π m π ^ m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_pow, truncToTrunc_map, hz, map_zero, map_zero]

/-- The original residue-field immersion factors through the shorter
base change, and its residue-field square remains Cartesian. -/
theorem exists_truncSpecialFibre {R K : Type} [CommRing R] [Field K] {π : R} {m n : ℕ}
    (hmn : m ≤ n) (hm : 0 < m) (red : R →+* K) (hπ : red π = 0)
    {T X X₀ : Scheme} {p : T ⟶ Spec (.of (Trunc π n))}
    {p' : X ⟶ Spec (.of (Trunc π m))} {p₀ : X₀ ⟶ Spec (.of K)}
    {v : X ⟶ T} {g : X₀ ⟶ T}
    (hv : IsPullback v p' p (Spec.map (CommRingCat.ofHom (truncToTrunc π hmn))))
    (hg : IsPullback g p₀ p (Spec.map (CommRingCat.ofHom (truncRed red hπ (hm.trans_le hmn))))) :
    ∃ u₀ : X₀ ⟶ X, IsPullback u₀ p₀ p' (Spec.map (CommRingCat.ofHom (truncRed red hπ hm))) ∧
      u₀ ≫ v = g := by
  let r := Spec.map (CommRingCat.ofHom (truncRed red hπ hm))
  have hr : r ≫ Spec.map (CommRingCat.ofHom (truncToTrunc π hmn)) =
      Spec.map (CommRingCat.ofHom (truncRed red hπ (hm.trans_le hmn))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, truncRed_comp_truncToTrunc]
  have w : g ≫ p = (p₀ ≫ r) ≫ Spec.map (CommRingCat.ofHom (truncToTrunc π hmn)) := by
    rw [Category.assoc, hr, hg.w]
  let u₀ := hv.lift g (p₀ ≫ r) w
  have hf : u₀ ≫ v = g := hv.lift_fst _ _ _
  have hs : u₀ ≫ p' = p₀ ≫ r := hv.lift_snd _ _ _
  have h : IsPullback (u₀ ≫ v) p₀ p (r ≫ Spec.map (CommRingCat.ofHom (truncToTrunc π hmn))) := by
    rwa [hf, hr]
  exact ⟨u₀, h.of_right hs hv, hf⟩

/-- On a given shorter base change of the flat scheme, local equations on
the longer lift whose overlaps agree modulo the shorter order glue to a
relative Cartier divisor lifting the prescribed special divisor. -/
theorem exists_truncRelativeCartier_of_principal_charts
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} (hπ : Irreducible π) {m n : ℕ} (hmn : m ≤ n) (hm : 0 < m)
    (red : R →+* K) (hred : Function.Surjective red) (hπ₀ : red π = 0)
    {T X X₀ : Scheme} {p : T ⟶ Spec (.of (Trunc π n))} [Flat p] [LocallyOfFinitePresentation p]
    {p' : X ⟶ Spec (.of (Trunc π m))} {p₀ : X₀ ⟶ Spec (.of K)}
    {v : X ⟶ T} {g : X₀ ⟶ T} [IsClosedImmersion g]
    (hv : IsPullback v p' p (Spec.map (CommRingCat.ofHom (truncToTrunc π hmn))))
    (hg : IsPullback g p₀ p (Spec.map (CommRingCat.ofHom (truncRed red hπ₀ (hm.trans_le hmn)))))
    {ι : Type*} (U : ι → T.affineOpens) (hU : ∀ t : T, ∃ i, t ∈ (U i).val)
    (a : ∀ i, Γ(T, (U i).val))
    (hcompat : ∀ i j, ∃ c : Γ(T, (U i).val ⊓ (U j).val), IsUnit c ∧
      truncChartParameter p ((U i).val ⊓ (U j).val) ^ m ∣
        c * chartRestrict inf_le_left (a i) - chartRestrict inf_le_right (a j))
    (I₀ : X₀.IdealSheafData) (hI₀ : IsEffectiveCartierDivisor I₀)
    (hI₀chart : ∀ i, I₀.ideal (chartPreimage g (U i)) =
        Ideal.span {(g.app (U i).val).hom (a i)}) :
    ∃ (u₀ : X₀ ⟶ X) (I : X.IdealSheafData),
      IsPullback u₀ p₀ p' (Spec.map (CommRingCat.ofHom (truncRed red hπ₀ hm))) ∧
      u₀ ≫ v = g ∧ IsRelativeEffectiveCartierDivisor p' I ∧ I.comap u₀ = I₀ := by
  have : Flat p' := MorphismProperty.of_isPullback (P := @Flat) hv inferInstance
  have : LocallyOfFinitePresentation p' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hv inferInstance
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (truncToTrunc π hmn))) :=
    IsClosedImmersion.spec_of_surjective _ (truncToTrunc_surjective π hmn)
  have : IsClosedImmersion v := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hv.flip inferInstance
  let r := truncRed red hπ₀ hm
  have hs : Function.Surjective r := truncRed_surjective hred hπ₀ hm
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom r)) :=
    IsClosedImmersion.spec_of_surjective _ hs
  have hnil : RingHom.ker r ≤ nilradical (Trunc π m) := by
    rw [truncRed_ker hred hπ hπ₀ hm, Ideal.span_singleton_le_iff_mem, mem_nilradical]
    exact ⟨m, by simpa only [Algebra.algebraMap_self_apply] using
      trunc_parameter_pow_eq_zero (B := Trunc π m) π m⟩
  let := subsingleton_spec_of_surjective_of_le_nilradical r hs hnil
  obtain ⟨u₀, hu₀, hcomm⟩ := exists_truncSpecialFibre hmn hm red hπ₀ hv hg
  have : IsClosedImmersion u₀ := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hu₀.flip inferInstance
  have hI₀chart' (z : X₀ ⟶ T) [IsAffineHom z] (hz : z = g) (i : ι) :
      I₀.ideal (chartPreimage z (U i)) = Ideal.span {(z.app (U i).val).hom (a i)} := by
    subst z
    exact hI₀chart i
  obtain ⟨I, hI, hres⟩ := exists_relativeCartier_of_principal_charts_mod r hs v hu₀
    U hU a (truncChartParameter p) m (truncChartParameter_pow_pullback_eq_zero hmn hv.w) hcompat I₀ hI₀
    (hI₀chart' (u₀ ≫ v) hcomm)
  exact ⟨u₀, I, hu₀, hcomm, hI, hres⟩

#print axioms exists_truncSpecialFibre
#print axioms exists_truncRelativeCartier_of_principal_charts

end HartshorneC
