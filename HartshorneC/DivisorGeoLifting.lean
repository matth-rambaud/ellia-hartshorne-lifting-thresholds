module

public import HartshorneC.DivisorVanishingFibre
public import HartshorneC.DivisorCurveRestriction
public import HartshorneC.IncidenceAbelFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.Divisors

namespace HartshorneC

section

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem exists_shortExact_cokernel_filtration_with_fac {F : C} (μ : ℕ → (F ⟶ F)) (m : ℕ)
    (hcomp : μ 1 ≫ μ m = μ (m + 1))
    (hExact : ∃ hzero : μ 1 ≫ (μ m ≫ cokernel.π (μ (m + 1))) = 0,
      (ShortComplex.mk (μ 1) (μ m ≫ cokernel.π (μ (m + 1))) hzero).Exact) :
    ∃ (d : cokernel (μ 1) ⟶ cokernel (μ (m + 1)))
      (e : cokernel (μ (m + 1)) ⟶ cokernel (μ m))
      (hz : d ≫ e = 0), cokernel.π (μ (m + 1)) ≫ e = cokernel.π (μ m) ∧
      (ShortComplex.mk d e hz).ShortExact := by
  obtain ⟨hzero, hex⟩ := hExact
  let d := cokernel.desc (μ 1) (μ m ≫ cokernel.π (μ (m + 1))) hzero
  have hd : cokernel.π (μ 1) ≫ d = μ m ≫ cokernel.π (μ (m + 1)) :=
    cokernel.π_desc _ _ _
  have : Mono d := (ShortComplex.exact_iff_mono_cokernel_desc _).mp hex
  have he : μ (m + 1) ≫ cokernel.π (μ m) = 0 := by
    rw [← hcomp, Category.assoc, cokernel.condition, comp_zero]
  let e := cokernel.desc (μ (m + 1)) (cokernel.π (μ m)) he
  have he' : cokernel.π (μ (m + 1)) ≫ e = cokernel.π (μ m) := cokernel.π_desc _ _ _
  have : Epi e := epi_of_epi_fac he'
  have hz : d ≫ e = 0 := by
    apply (cancel_epi (cokernel.π (μ 1))).mp
    rw [← Category.assoc, hd, Category.assoc, he', cokernel.condition, comp_zero]
  refine ⟨d, e, hz, he', { exact := ?_, mono_f := ‹Mono d›, epi_g := ‹Epi e› }⟩
  apply ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk d e hz)
  refine CokernelCofork.IsColimit.ofπ' _ _ fun f hf => ?_
  have hfac : μ m ≫ (cokernel.π (μ (m + 1)) ≫ f) = 0 := by
    rw [← Category.assoc, ← hd, Category.assoc, hf, comp_zero]
  refine ⟨cokernel.desc (μ m) _ hfac, ?_⟩
  apply (cancel_epi (cokernel.π (μ (m + 1)))).mp
  rw [← Category.assoc, he', cokernel.π_desc]

end

private theorem geo_trunc_parameter_pow_eq_zero
    {R : Type} [CommRing R] (π : R) (n : ℕ) :
    truncMap π n π ^ n = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- First cohomology vanishing on the special fibre lifts sections over a flat
principal truncation. Each transition lifts through the first quotient. -/
theorem surjective_pullbackGlobalSections_of_trunc_fibre
    {R K : Type} [CommRing R] [IsDomain R] [CommRing K] (π : R) (hπ : π ≠ 0)
    (n : ℕ) (hn : 0 < n) (red : Trunc π n →+* K) (hs : Function.Surjective red)
    (hk : RingHom.ker red = Ideal.span {truncMap π n π})
    {X X₀ : Scheme} [HasExt.{0} X.Modules] [HasExt.{0} X₀.Modules]
    {p : X ⟶ Spec (.of (Trunc π n))} [Flat p]
    {p₀ : X₀ ⟶ Spec (.of K)} {g : X₀ ⟶ X}
    (h : IsPullback g p₀ p (Spec.map (CommRingCat.ofHom red))) (L : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (hv : Subsingleton (Ext.{0} X₀.unitModule ((Scheme.Modules.pullback g).obj L) 1)) :
    Function.Surjective (pullbackGlobalSections g L) := by
  let t := truncMap π n π
  let μ : ℕ → (L ⟶ L) := fun m => fibreScalarMul p L (t ^ m)
  have : SheafOfModules.IsFiniteLocallyFreeOfRank L 1 :=
    (Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X L).mp
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hL)
  have hg : IsClosedImmersion g := MorphismProperty.IsStableUnderBaseChange.of_isPullback h.flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom red) hs)
  obtain ⟨e, he⟩ := fibre_cokernelIso red t hs hk h L
  have hfirst : Subsingleton (Ext.{0} X.unitModule (cokernel (μ 1)) 1) := by
    simpa [μ] using subsingleton_ext_of_iso_target X.unitModule e.symm 1
      (subsingleton_ext_unit_pushforward_of_closedImmersion g _ 1 hv)
  have hstep (m : ℕ) (hm : m < n) :
      ∃ (q : cokernel (μ (m + 1)) ⟶ cokernel (μ m)),
        cokernel.π (μ (m + 1)) ≫ q = cokernel.π (μ m) ∧
        Function.Surjective (q.app ⊤) := by
    have hc : μ 1 ≫ μ m = μ (m + 1) := by
      ext U x
      change fibreScalar p U (t ^ m) • (fibreScalar p U (t ^ 1) • x) =
        fibreScalar p U (t ^ (m + 1)) • x
      rw [smul_smul, ← map_mul, ← pow_add]
    have hex : ∃ hz : μ 1 ≫ (μ m ≫ cokernel.π (μ (m + 1))) = 0,
        (ShortComplex.mk (μ 1) (μ m ≫ cokernel.π (μ (m + 1))) hz).Exact := by
      simpa only [μ, pow_one] using fibre_graded_exact π hπ n m hm p L
    obtain ⟨d, q, hzero, hq, hE⟩ := exists_shortExact_cokernel_filtration_with_fac μ m hc hex
    exact ⟨q, hq, surjective_appTop_of_ext_one_left hE hfirst⟩
  have hnil : μ n = 0 := by
    ext U x
    change fibreScalar p U (t ^ n) • x = 0
    rw [geo_trunc_parameter_pow_eq_zero π n, map_zero, zero_smul]
  have : IsIso (cokernel.π (μ n)) := cokernel.π_of_zero hnil
  have htop : Function.Surjective ((cokernel.π (μ n)).app ⊤) :=
    (ConcreteCategory.bijective_of_isIso ((cokernel.π (μ n)).app ⊤)).2
  have hsurj (m : ℕ) (hm : m ≤ n) : Function.Surjective ((cokernel.π (μ (n - m))).app ⊤) := by
    induction m with
    | zero => simpa using htop
    | succ m ih =>
        have hc : n - (m + 1) + 1 = n - m := by omega
        obtain ⟨q, hq, hqs⟩ := hstep (n - (m + 1)) (by omega)
        have hprev : Function.Surjective ((cokernel.π (μ (n - (m + 1) + 1))).app ⊤) :=
          (congrArg (fun i => Function.Surjective ((cokernel.π (μ i)).app ⊤)) hc).mpr (ih (by omega))
        intro z
        obtain ⟨y, hy⟩ := hqs z
        obtain ⟨x, hx⟩ := hprev y
        refine ⟨x, ?_⟩
        have hfac := congrArg (fun f => f.app ⊤ x) hq
        refine hfac.symm.trans ?_
        change q.app ⊤ ((cokernel.π (μ (n - (m + 1) + 1))).app ⊤ x) = z
        rw [hx, hy]
  have hidx : n - (n - 1) = 1 := by omega
  have h1 : Function.Surjective ((cokernel.π (μ 1)).app ⊤) :=
    (congrArg (fun i => Function.Surjective ((cokernel.π (μ i)).app ⊤)) hidx).mp
      (hsurj (n - 1) (by omega))
  have heTop : Function.Surjective (e.hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).2
  have h1' : Function.Surjective ((cokernel.π (fibreScalarMul p L t)).app ⊤) :=
    (congrArg (fun a => Function.Surjective ((cokernel.π (fibreScalarMul p L a)).app ⊤))
      (pow_one t)).mp h1
  intro z
  obtain ⟨y, hy⟩ := heTop z
  obtain ⟨x, hx⟩ := h1' y
  refine ⟨x, ?_⟩
  rw [pullbackGlobalSections_eq_unit g L, ← he]
  change e.hom.app ⊤ ((cokernel.π (fibreScalarMul p L t)).app ⊤ x) = z
  rw [hx, hy]

/-- A Cartier divisor lifts flatly over the truncation when its invertible
sheaf lifts and its first cohomology vanishes on the special fibre. -/
theorem exists_relativeCartier_of_trunc_fibre
    {R K : Type} [CommRing R] [IsDomain R] [Field K] (π : R) (hπ : π ≠ 0)
    (n : ℕ) (hn : 0 < n) (red : Trunc π n →+* K) (hs : Function.Surjective red)
    (hk : RingHom.ker red = Ideal.span {truncMap π n π})
    {X X₀ : Scheme} [HasExt.{0} X.Modules] [HasExt.{0} X₀.Modules]
    {p : X ⟶ Spec (.of (Trunc π n))} [Flat p] [LocallyOfFinitePresentation p]
    {p₀ : X₀ ⟶ Spec (.of K)} {g : X₀ ⟶ X}
    (h : IsPullback g p₀ p (Spec.map (CommRingCat.ofHom red))) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (D₀ : X₀.IdealSheafData) [IsEffectiveCartierDivisor D₀]
    (e : (Scheme.Modules.pullback g).obj L ≅ invertibleSheaf D₀)
    (hv : Subsingleton (Ext.{0} X₀.unitModule (invertibleSheaf D₀) 1)) :
    ∃ D : X.IdealSheafData, D.comap g = D₀ ∧ IsRelativeEffectiveCartierDivisor p D := by
  let _ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L :=
    inferInstanceAs (SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
  let _ : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr inferInstance
  have hLift := surjective_pullbackGlobalSections_of_trunc_fibre π hπ n hn red hs hk h L
    (subsingleton_ext_of_iso_target X₀.unitModule e.symm 1 hv)
  have : SheafOfModules.IsInvertible X₀.sheaf.obj X₀.ringCatSheaf.property
      ((Scheme.Modules.pullback g).obj L) := pullback_isInvertible g L
  obtain ⟨s, hs₀⟩ := hLift (e.inv.app ⊤ (divisorSheafGlobalSection D₀))
  let D := Stacks.Divisors.zeroScheme X L s
  have hD : D.comap g = D₀ := by
    dsimp [D]
    rw [← zeroScheme_pullback, hs₀]
    exact (Stacks.AbelMap.zeroScheme_hom_app e.symm _).trans (zeroScheme_canonicalSection D₀)
  refine ⟨D, hD, isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres p D
    (Stacks.AbelMap.isLocallyPrincipal_zeroScheme L s) ?_⟩
  let b := Spec.map (CommRingCat.ofHom red)
  have hb : IsClosedImmersion b := IsClosedImmersion.spec_of_surjective _ hs
  have hsupp : Function.Surjective b := by
    intro x
    change x ∈ Set.range (PrimeSpectrum.comap red)
    rw [range_comap_of_surjective _ _ hs]
    change RingHom.ker red ≤ x.asIdeal
    rw [hk, Ideal.span_singleton_le_iff_mem]
    exact x.isPrime.mem_of_pow_mem n (geo_trunc_parameter_pow_eq_zero π n ▸ x.asIdeal.zero_mem)
  intro x
  obtain ⟨z, rfl⟩ := hsupp x
  let c := IncidenceAbel.fibreComparison h z
  have : IsIso (b.residueFieldMap z) :=
    isIso_residueFieldMap_of_stalkMap_surjective b z (b.stalkMap_surjective z)
  have : IsIso c := inferInstanceAs (IsIso (IncidenceAbel.fibreComparison h z))
  have : IsIso (p₀.fiberι z) :=
    (IsPullback.of_hasPullback p₀ _).isIso_fst_of_isIso (isIso_fromSpecResidueField_of_field K z)
  have hc : D₀.comap (p₀.fiberι z) = (D.comap (p.fiberι (b z))).comap c := by
    rw [← hD, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      IncidenceAbel.fibreComparison_fiberι h z]
  have hcart : IsEffectiveCartierDivisor (D₀.comap (p₀.fiberι z)) :=
    isPullbackDefined_of_flat (p₀.fiberι z) _ inferInstance
  rw [hc] at hcart
  have ht := isPullbackDefined_of_flat (inv c) _ hcart
  have hi : ((D.comap (p.fiberι (b z))).comap c).comap (inv c) =
      D.comap (p.fiberι (b z)) := by
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  exact hi ▸ ht

end HartshorneC
