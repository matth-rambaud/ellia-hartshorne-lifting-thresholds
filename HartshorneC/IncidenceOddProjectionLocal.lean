module

public import HartshorneC.IncidenceOddProjectionAvoidance
public import HartshorneC.DivisorOddBertiniHorizontal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.TestModuleStalk
public import HartshorneC.IncidenceOddProjectionPairs
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkFree
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.Multiplication
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ExceptionalFromChartSupplement
public import StacksFrontier.RingTheory.LocalRing.MinimalGenerators

/-! Local generators for the first jets at a prescribed singleton fibre. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Stacks.Ample Stacks.Divisors Stacks.ModuleStalk Stacks.ProjectiveFromSections
open Stacks.SectionsVanishingOnSubscheme
open scoped Stacks.ModuleStalk

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Adding elements of the square of the maximal ideal to a generating
family of the maximal ideal preserves generation. -/
theorem ideal_span_add_sq_eq_maximalIdeal {R ι : Type*}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (a b : ι → R) (ha : Ideal.span (Set.range a) = maximalIdeal R)
    (hb : ∀ i, b i ∈ maximalIdeal R ^ 2) :
    Ideal.span (Set.range fun i => a i + b i) = maximalIdeal R := by
  let m := maximalIdeal R
  let J := Ideal.span (Set.range fun i => a i + b i)
  have hJ : J ≤ m := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact m.add_mem (show a i ∈ maximalIdeal R by rw [← ha]; exact Ideal.subset_span ⟨i, rfl⟩)
      ((Ideal.pow_le_self (by decide : 2 ≠ 0)) (hb i))
  refine le_antisymm hJ ?_
  apply Submodule.le_of_le_smul_of_le_jacobson m.fg_of_isNoetherianRing
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  change m ≤ J ⊔ m • m
  change maximalIdeal R ≤ J ⊔ m • m
  rw [← ha, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have haJ : a i + b i ∈ J := Ideal.subset_span ⟨i, rfl⟩
  have hbJ : -b i ∈ m • m := by
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact (m ^ 2).neg_mem (hb i)
  exact Submodule.mem_sup.mpr ⟨a i + b i, haJ, -b i, hbJ, by abel⟩

/-- If a correction vanishes on the square of the point ideal, its
coordinate in any stalk basis lies in the squared maximal ideal. -/
theorem stalkCoord_mem_sq_of_vanishing {X : Scheme} {L : X.Modules}
    [IsInvertibleModule X L] {x : X} (hx : IsClosed ({x} : Set X))
    (I : X.IdealSheafData) (hI : (I.support : Set X) = {x})
    {b : L.presheaf.stalk x} (hb : IsStalkBasis L x b)
    (s : Γ(L, ⊤)) (hs : pullbackGlobalSections (I ^ 2).subschemeι L s = 0) :
    hb.coord ((L.presheaf.Γgerm x).hom s) ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  let g := (I ^ 2).subschemeι
  have hr : Set.range g = (I.support : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact congrArg SetLike.coe (Scheme.IdealSheafData.support_pow I 2 (by decide))
  obtain ⟨y, rfl⟩ : x ∈ Set.range g := by rw [hr, hI]; rfl
  let c := hb.coord ((L.presheaf.Γgerm (g y)).hom s)
  have hcoord : c • b = (L.presheaf.Γgerm (g y)).hom s := hb.smul_coord _
  have hg : pullbackStalk g L y ((L.presheaf.Γgerm (g y)).hom s) =
      (((Scheme.Modules.pullback g).obj L).presheaf.Γgerm y).hom
        (pullbackGlobalSections g L s) := by
    rw [pullbackGlobalSections_eq_unit]
    exact pullbackStalk_germ g L y ⊤ trivial s
  rw [← hcoord, pullbackStalk_smul, hs, map_zero] at hg
  have hc : (g.stalkMap y).hom c = 0 :=
    (hb.pullbackStalk (p := g) (x := y)).injective (by simpa only [zero_smul] using hg)
  have hk : RingHom.ker (g.stalkMap y).hom ≤ maximalIdeal (X.presheaf.stalk (g y)) ^ 2 := by
    rw [IdealSheafData.ker_stalkMap_subschemeι, IdealSheafData.stalk_pow]
    refine Ideal.pow_right_mono ?_ 2
    exact (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support I (g y)).mpr
      (by change g y ∈ (I.support : Set X); rw [← hr]; exact ⟨y, rfl⟩)
  exact hk (RingHom.mem_ker.mpr hc)

/-- A spanning family of germs in the maximal-ideal part of a line-bundle
stalk contains a minimal set of generators in any given frame. -/
theorem exists_sections_with_coordinates_spanning {X : Scheme} [IsLocallyNoetherian X]
    (L : X.Modules) {x : X} {b : L.presheaf.stalk x} (hb : IsStalkBasis L x b)
    {V : Type} (s : V → Γ(L, ⊤)) (n : ℕ)
    (hn : (maximalIdeal (X.presheaf.stalk x)).spanFinrank = n)
    (hs : Submodule.span (X.presheaf.stalk x)
      (Set.range fun v => (L.presheaf.Γgerm x).hom (s v)) = maximalSmul L x) :
    ∃ t : Fin n → V,
      Ideal.span (Set.range fun i => hb.coord ((L.presheaf.Γgerm x).hom (s (t i)))) =
        maximalIdeal (X.presheaf.stalk x) := by
  let c (v : V) := hb.coord ((L.presheaf.Γgerm x).hom (s v))
  have hc : Ideal.span (Set.range c) = maximalIdeal (X.presheaf.stalk x) := by
    change Submodule.span _ (Set.range c) = _
    rw [show Set.range c = hb.coord '' Set.range (fun v => (L.presheaf.Γgerm x).hom (s v)) by
      exact Set.range_comp _ _]
    change Submodule.span _ ((hb.coord.toLinearMap) '' _) = _
    rw [← Submodule.map_span, hs, maximalSmul, Submodule.map_smul'', Submodule.map_top,
      LinearEquiv.range, Ideal.smul_eq_mul, Ideal.mul_top]
  obtain ⟨a, ha, hspan⟩ := exists_fn_mem_ofList_eq_maximalIdeal_of_span_eq hc
  rw [ofList_ofFn_eq_span_range] at hspan
  choose v hv using ha
  subst n
  exact ⟨v, by simpa only [c, hv] using hspan⟩

/-- A sufficiently ample surface has a finite four-section morphism with
a prescribed unramified singleton fibre. The degree of the ample power
can be required to exceed any given bound. -/
theorem exists_high_power_projection_unramified_singleton_fibre
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [NoetherianSpace X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 2)
    (x : X) (hx : IsClosed ({x} : Set X))
    (h₂ : (maximalIdeal (X.presheaf.stalk x)).spanFinrank = 2)
    (H : X.Modules) [IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H) (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧
      let L := tensorPowModule X H (d : ℤ)
      ∃ (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s),
        let F := projectionOfSections f s hs
        IsFinite F ∧ UnramifiedAt F x ∧ F.base ⁻¹' {F x} = {x} := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X)
  let B := I ^ 2
  have hI : (I.support : Set X) = {x} := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hB : B.support = I.support := Scheme.IdealSheafData.support_pow I 2 (by decide)
  have hxI : x ∈ I.support := by
    change x ∈ (I.support : Set X)
    rw [hI]
    rfl
  have hxB : x ∈ B.support := hB.symm ▸ hxI
  let ha := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨b, hb⟩ := exists_twist_vanishingSections_nonvanishing_off_support f B H ha
  obtain ⟨c, hc⟩ := exists_bound_span_germ_vanishingSections_eq_maximalSmul k f H ha I x
    (stalk_vanishingIdeal_closedPoint_eq_maximalIdeal hx)
  obtain ⟨d, hd, σ, _⟩ :=
    Stacks.AmpleGlobalGeneration.exists_le_generatingSections_tensorPowModule H ha
      (max (max b.toNat c.toNat) (max 1 N))
  have hbd : b ≤ (d : ℤ) := by
    have := (le_max_left b.toNat c.toNat).trans ((le_max_left _ _).trans hd)
    omega
  have hcd : c ≤ (d : ℤ) := by
    have := (le_max_right b.toNat c.toNat).trans ((le_max_left _ _).trans hd)
    omega
  let L := tensorPowModule X H (d : ℤ)
  let a : σ.I → Γ(L, ⊤) := fun i =>
    Stacks.NonvanishingSpelling.sectionsEquiv X L (σ.s i)
  have haGen : GeneratesStalks a :=
    generatesStalks_of_epi_freeHomEquiv_symm a (by
      simpa only [a, Equiv.symm_apply_apply] using σ.epi)
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks a haGen x
  let t₀ := a i
  have ht₀ := Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L t₀ hi
  let V₁ := vanishingSections k f I H (d : ℤ)
  let v₁ : V₁ → Γ(L, ⊤) := fun v => v.val
  obtain ⟨t₂, ht₂⟩ := exists_sections_with_coordinates_spanning L ht₀ v₁ 2 h₂ (hc d hcd)
  let t₃ : Fin 3 → Γ(L, ⊤) := Fin.lastCases 0 (fun j => v₁ (t₂ j))
  let V := vanishingSections k f B H (d : ℤ)
  let : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap f)
  let ψ : V →ₗ[k] Γ(L, ⊤) := (vanishingSections k f B H (d : ℤ)).subtype
  have hg (y : X) (hy : y ≠ x) : ∃ v, y ∈ nonvanishingLocus L (ψ v) := by
    obtain ⟨s, hs, hnv⟩ := hb d hbd y (by
      change y ∉ (B.support : Set X)
      rw [hB, hI]
      exact hy)
    exact ⟨⟨s, hs⟩, hnv⟩
  have htvan (j : Fin 3) : (L.presheaf.Γgerm x).hom (t₃ j) ∈ maximalSmul L x := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [show t₃ (Fin.last 2) = 0 from Fin.lastCases_last, map_zero]
      exact Submodule.zero_mem _
    · simpa only [t₃, Fin.lastCases_castSucc] using
        Γgerm_mem_maximalSmul_of_mem_vanishingSections k f I H d x hxI (t₂ j)
  have htv (j : Fin 3) (v : V) : x ∉ nonvanishingLocus L (ψ v + t₃ j) := by
    rw [mem_nonvanishingLocus_iff, not_not, map_add]
    exact Submodule.add_mem _
      (Γgerm_mem_maximalSmul_of_mem_vanishingSections k f B H d x hxB v) (htvan j)
  obtain ⟨s, hs, hsingle⟩ :=
    exists_projectionOfSections_singleton_fibre f hdim x L V ψ t₃ t₀ hg htv hi
  let τ : Fin 4 → Γ(L, ⊤) := Fin.cons t₀ (fun j => ψ (s j) + t₃ j)
  have hamp : Scheme.Modules.IsAmple X L :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple X L).mp
      (Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple H d
        ((le_max_left 1 N).trans ((le_max_right _ _).trans hd)) ha)
  have hfin : IsFinite (projectionOfSections f τ hs) := isFinite_projectionOfSections f hamp τ hs
  have hgood : x ∈ nvCover τ 0 := hi
  let coeff (t : Γ(L, ⊤)) := ht₀.coord ((L.presheaf.Γgerm x).hom t)
  have hspan₃ : Ideal.span (Set.range fun j => coeff (t₃ j)) = maximalIdeal (X.presheaf.stalk x) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · change coeff (t₃ (Fin.last 2)) ∈ _
        rw [show t₃ (Fin.last 2) = 0 from Fin.lastCases_last]
        change ht₀.coord ((L.presheaf.Γgerm x).hom 0) ∈ _
        rw [map_zero, map_zero]
        exact Ideal.zero_mem _
      · rw [← ht₂]
        exact Ideal.subset_span ⟨j, by simp [t₃, coeff]⟩
    · rw [← ht₂]
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, by simp [t₃, coeff]⟩
  have hsq (j : Fin 3) : coeff (ψ (s j)) ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 :=
    stalkCoord_mem_sq_of_vanishing hx I hI ht₀ (ψ (s j)) (s j).property
  have hspan : Ideal.span (Set.range fun j : Fin 3 => coeff (τ j.succ)) =
      maximalIdeal (X.presheaf.stalk x) := by
    have he (j : Fin 3) : coeff (τ j.succ) = coeff (t₃ j) + coeff (ψ (s j)) := by
      change coeff (ψ (s j) + t₃ j) = _
      simp only [coeff, map_add]
      exact add_comm _ _
    simp only [he]
    exact ideal_span_add_sq_eq_maximalIdeal (fun j => coeff (t₃ j)) (fun j => coeff (ψ (s j))) hspan₃ hsq
  have hratio (j : Fin 3) :
      (X.presheaf.germ (nvCover τ 0) x hgood).hom (ratio τ 0 j.succ) = coeff (τ j.succ) := by
    have he := Stacks.ImmersionEvaluationSurjective.germ_ratio_smul_Γgerm τ 0 j.succ hgood
    exact (ht₀.coord_smul _).symm.trans (congrArg ht₀.coord he)
  have hspan' : Ideal.span (Set.range fun j : {j : Fin 4 // j ≠ 0} =>
      (X.presheaf.germ (nvCover τ 0) x hgood).hom (ratio τ 0 j.val)) =
      maximalIdeal (X.presheaf.stalk x) := by
    rw [← hspan]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      revert hj
      refine Fin.cases (fun hj => (hj rfl).elim) (fun j _ => ?_) j
      exact ⟨j, (hratio j).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.succ, Fin.succ_ne_zero j⟩, hratio j⟩
  exact ⟨d, (le_max_right 1 N).trans ((le_max_right _ _).trans hd), τ, hs, hfin,
    unramifiedAt_projectionOfSections_of_span_ratios f τ hs x hx 0 hgood hspan', hsingle⟩

#print axioms exists_high_power_projection_unramified_singleton_fibre
#print axioms exists_sections_with_coordinates_spanning
#print axioms ideal_span_add_sq_eq_maximalIdeal
#print axioms stalkCoord_mem_sq_of_vanishing

end HartshorneC
