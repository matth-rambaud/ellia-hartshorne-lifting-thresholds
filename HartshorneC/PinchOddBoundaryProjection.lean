module

public import HartshorneC.PinchOddBoundaryLocal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Hom TopologicalSpace IsLocalRing
open Stacks.Ample Stacks.Divisors Stacks.ProjectiveFromSections
open Stacks.ImmersionEvaluationSurjective Opposite

namespace HartshorneC.OddSplit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem stalkMap_baseGerm {k : Type} [Field k] {T X : Scheme}
    (j : T ⟶ X) (f : X ⟶ Spec (.of k)) (y : T) (c : k) :
    (j.stalkMap y).hom (baseGerm f (j y) c) = baseGerm (j ≫ f) y c := by
  have hh := j.germ_stalkMap_apply ⊤ y trivial (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  change (j.stalkMap y).hom (baseGerm f (j y) c) = _ at hh
  exact hh.trans (by simp only [baseGerm, RingHom.comp_apply, Scheme.Hom.comp_appTop,
    ConcreteCategory.comp_apply]; rfl)

private theorem stalkMap_ratio {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k))
    {L : X.Modules} [IsInvertibleModule X L] (s : Fin 4 → Γ(L, ⊤))
    (i j : Fin 4) (y : (nvCover s i).toScheme) :
    ((nvCover s i).ι.stalkMap y).hom
      ((X.presheaf.germ (nvCover s i) ((nvCover s i).ι y) y.property).hom (ratio s i j)) =
      (((nvCover s i).toScheme).presheaf.Γgerm y).hom
        (ratioOn f (s i) (s j) (nvCover s i) le_rfl) := by
  let U := nvCover s i
  have happ : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app_self, Scheme.Opens.topIso_inv]
    exact (X.presheaf.map_comp _ _).symm.trans
      (congrArg X.presheaf.map (Subsingleton.elim _ _))
  have hg : X.presheaf.germ U (U.ι y) y.property ≫ U.ι.stalkMap y =
      U.topIso.inv ≫ U.toScheme.presheaf.Γgerm y := by
    rw [← happ, Scheme.Hom.appLE, Category.assoc]
    exact (Scheme.Hom.germ_stalkMap U.ι U y y.property).trans
      (congrArg (fun k => U.ι.app U ≫ k)
        (TopCat.Presheaf.germ_res U.toScheme.presheaf
          (homOfLE U.ι_preimage_self.ge) y (by trivial)).symm)
  exact ConcreteCategory.congr_hom hg (ratio s i j)

/-- Where the denominator coordinate is nonzero, a nonzero derivative of
one other ratio along the smooth boundary curve makes the projection
unramified. The boundary equation supplies the transverse parameter. -/
theorem unramifiedAt_projectionOfSections_of_boundary_derivative
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {L : X.Modules} [IsInvertibleModule X L]
    (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s)
    [LocallyOfFiniteType (projectionOfSections f s hs)]
    (i i₀ i₁ : Fin 4) (hi₀ : i₀ ≠ i) (hi₁ : i₁ ≠ i) (hne : i₁ ≠ i₀)
    :
    let U := nvCover s i
    let J := (AlgebraicGeometry.zeroScheme X L (s i₀)).comap U.ι
    let q := J.subschemeι ≫ U.ι ≫ f
    ∀ [SmoothOfRelativeDimension 1 q] (y : J.subscheme)
      (_hy : IsClosed ({y} : Set J.subscheme))
      (_hx : IsClosed ({U.ι (J.subschemeι y)} : Set X)),
      let b := J.subschemeι.appTop (ratioOn f (s i) (s i₁) U le_rfl)
      y ∈ nonvanishingLocus (relativeDifferentials q)
        ((universalRelativeDerivation q).d (X := op ⊤) b) →
      UnramifiedAt (projectionOfSections f s hs) (U.ι (J.subschemeι y)) := by
  intro U J q hq y hy hx b hb
  classical
  let z := J.subschemeι y
  let x := U.ι z
  let ρ := (U.ι.stalkMap z).hom
  let τ := (J.subschemeι.stalkMap y).hom
  have hτ : Function.Surjective τ := J.subschemeι.stalkMap_surjective y
  have hρ' : IsIso (U.ι.stalkMap z) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 z
  have hρ : Function.Bijective ρ := ConcreteCategory.bijective_of_isIso (U.ι.stalkMap z)
  let a := (U.toScheme.presheaf.Γgerm z).hom (ratioOn f (s i) (s i₀) U le_rfl)
  let w := (U.toScheme.presheaf.Γgerm z).hom (ratioOn f (s i) (s i₁) U le_rfl)
  have ha : RingHom.ker τ = Ideal.span {a} := by
    change RingHom.ker (J.subschemeι.stalkMap y).hom = _
    rw [IdealSheafData.ker_stalkMap_subschemeι, IdealSheafData.stalk_comap]
    exact (stalk_ratioOn f (s i) (s i₀) le_rfl z).symm
  obtain ⟨d, hd⟩ := span_centered_germ_eq_maximalIdeal_of_nonvanishing_derivative q y hy b hb
  have hw : τ (w - baseGerm (U.ι ≫ f) z d) = (J.subscheme.presheaf.Γgerm y).hom b -
      baseGerm q y d := by
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (J.subschemeι.germ_stalkMap_apply ⊤ y trivial _) (stalkMap_baseGerm _ _ _ _)
  have hpair : Ideal.span {a, w - baseGerm (U.ι ≫ f) z d} =
      maximalIdeal (U.toScheme.presheaf.stalk z) := by
    rw [Ideal.span_insert, ← ha, sup_comm, RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective τ hτ,
      Ideal.map_span, Set.image_singleton, hw, hd, maximalIdeal_comap]
  let r (j : Fin 4) := (X.presheaf.germ U x z.property).hom (ratio s i j)
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  have hex (j : Fin 4) : ∃ c : k, residue _ (baseGerm f x c) = residue _ (r j) :=
    (bijective_algebraMap_residueField_of_isClosed f x hx).surjective _
  choose c hc using hex
  let value (j : {j : Fin 4 // j ≠ i}) : k :=
    if j.val = i₀ then 0 else if j.val = i₁ then d else c j.val
  let m := maximalIdeal (X.presheaf.stalk x)
  let K := Ideal.span (Set.range fun j : {j : Fin 4 // j ≠ i} =>
    r j.val - baseGerm f x (value j))
  have hmap (j : Fin 4) (v : k) :
      ρ (r j - baseGerm f x v) =
        (U.toScheme.presheaf.Γgerm z).hom (ratioOn f (s i) (s j) U le_rfl) -
          baseGerm (U.ι ≫ f) z v := by
    rw [map_sub, stalkMap_ratio f s i j z, stalkMap_baseGerm]
  have hspace : K = m := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change r j.val - baseGerm f x (value j) ∈ maximalIdeal (X.presheaf.stalk x)
      by_cases hj₀ : j.val = i₀
      · rw [show value j = 0 by simp [value, hj₀], hj₀,
          ← maximalIdeal_comap ρ, Ideal.mem_comap, hmap, map_zero, sub_zero, ← hpair]
        exact Ideal.subset_span (Set.mem_insert _ _)
      by_cases hj₁ : j.val = i₁
      · rw [show value j = d by simp [value, hj₁, hne], hj₁, ← maximalIdeal_comap ρ,
          Ideal.mem_comap, hmap, ← hpair]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · rw [show value j = c j.val by simp [value, hj₀, hj₁]]
        rw [← ker_residue, RingHom.mem_ker, map_sub, hc, sub_self]
    · have hK : Ideal.span {a, w - baseGerm (U.ι ≫ f) z d} ≤ Ideal.map ρ K := by
        apply Ideal.span_le.mpr
        have hmem₀ : r i₀ - baseGerm f x (value ⟨i₀, hi₀⟩) ∈ K :=
          Ideal.subset_span ⟨⟨i₀, hi₀⟩, rfl⟩
        have hmem₁ : r i₁ - baseGerm f x (value ⟨i₁, hi₁⟩) ∈ K :=
          Ideal.subset_span ⟨⟨i₁, hi₁⟩, rfl⟩
        have e₀ := Ideal.mem_map_of_mem ρ hmem₀
        have e₁ := Ideal.mem_map_of_mem ρ hmem₁
        rw [hmap] at e₀ e₁
        simp only [value, ite_eq_left rfl, map_zero, sub_zero] at e₀
        simp only [value, ite_eq_right hne] at e₁
        rintro _ (rfl | rfl)
        · exact e₀
        · exact e₁
      rw [hpair] at hK
      have h := Ideal.comap_mono (f := ρ) hK
      rwa [maximalIdeal_comap, Ideal.comap_map_of_surjective ρ hρ.surjective, ← RingHom.ker_eq_comap_bot,
        (RingHom.injective_iff_ker_eq_bot _).mp hρ.injective, sup_bot_eq] at h
  exact unramifiedAt_projectionOfSections_of_span_centered_ratios f s hs x hx i z.property value hspace

#print axioms unramifiedAt_projectionOfSections_of_boundary_derivative

end HartshorneC.OddSplit
