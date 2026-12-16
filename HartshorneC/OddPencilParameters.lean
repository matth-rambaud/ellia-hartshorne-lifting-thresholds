module
public import HartshorneC.OddPencilRatio

/-! Local parameters along a transverse pencil. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

private theorem lft_aux {Y Z : Scheme.{0}} (g : Y ⟶ Z) [Smooth g] : LocallyOfFiniteType g := inferInstance

theorem complementary_parameter (C : X.IdealSheafData)
    [SmoothOfRelativeDimension 1 (C.subschemeι ≫ f)]
    (x : X) (hx : IsClosed ({x} : Set X)) (hxC : x ∈ C.support) :
    ∃ b : X.presheaf.stalk x, IdealSheafData.stalk C x ⊔ Ideal.span {b} =
      maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨y,rfl⟩ := (show x ∈ Set.range C.subschemeι by rwa [C.range_subschemeι])
  have hy : IsClosed ({y} : Set C.subscheme) := by
    rw [C.subschemeι.isClosedEmbedding.isClosed_iff_image_isClosed, Set.image_singleton]
    exact hx
  let R := C.subscheme.presheaf.stalk y
  let q := C.subschemeι ≫ f
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 _
  have : IsRegularLocalRing R := isRegularLocalRing_stalk_of_smooth_over_field q y
  have : LocallyOfFiniteType q := lft_aux _
  have : IsLocallyNoetherian C.subscheme := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (C.subscheme.presheaf.stalk y))
  have hr := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  have hl := smooth_local_dimension 1 q y
  rw [topologicalKrullDimAt_eq_krullDimOfRing_stalk k C.subscheme q y hy] at hl
  have ho : (maximalIdeal R).spanFinrank = 1 := by
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact_mod_cast hr.trans hl
  obtain ⟨⟨a,ha⟩⟩ := ((maximalIdeal R).spanFinrank_eq_one_iff.mp ho).1
  let σ := (C.subschemeι.stalkMap y).hom
  have hσ := C.subschemeι.stalkMap_surjective y
  obtain ⟨b,hb⟩ := hσ a
  refine ⟨b,?_⟩
  have he : Ideal.map σ (Ideal.span {b}) = maximalIdeal R := by
    rw [Ideal.map_span, Set.image_singleton, show σ b = a from hb]
    exact ha.symm
  rw [← IdealSheafData.ker_stalkMap_subschemeι, sup_comm, ← maximalIdeal_comap σ,
    ← he, Ideal.comap_map_of_surjective σ hσ, RingHom.ker_eq_comap_bot]

theorem transverse_parameters (t a b : Γ(L,⊤)) {U : X.Opens} (ht : U ≤ nvOpen L t)
    (y : U.toScheme) (ha : U.ι y ∈ (AlgebraicGeometry.zeroScheme X L a).support)
    (hb : U.ι y ∈ (AlgebraicGeometry.zeroScheme X L b).support)
    (hcut : let C := AlgebraicGeometry.zeroScheme X L a
            let D := AlgebraicGeometry.zeroScheme X L b
            SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) :
    Ideal.span {(U.toScheme.presheaf.Γgerm y).hom (ratioOn f t a U ht),
      (U.toScheme.presheaf.Γgerm y).hom (ratioOn f t b U ht)} =
        maximalIdeal (U.toScheme.presheaf.stalk y) := by
  let C := AlgebraicGeometry.zeroScheme X L a
  let D := AlgebraicGeometry.zeroScheme X L b
  let x := U.ι y
  have hx : x ∈ (C ⊔ D).support := by rw [Scheme.IdealSheafData.support_sup]; exact ⟨ha,hb⟩
  obtain ⟨hred,hc⟩ := reduced_of_iterated_cut f C D hcut
  have hm : IdealSheafData.stalk (C ⊔ D) x = maximalIdeal (X.presheaf.stalk x) := by
    obtain ⟨z,hz⟩ := (show x ∈ Set.range (C ⊔ D).subschemeι by rwa [Scheme.IdealSheafData.range_subschemeι])
    rw [← hz, ← IdealSheafData.ker_stalkMap_subschemeι]
    exact ker_stalkMap_eq_maximalIdeal_of_reduced_closed_support _ hc _
  have hs : IdealSheafData.stalk (C ⊔ D) x = IdealSheafData.stalk C x ⊔ IdealSheafData.stalk D x := by
    obtain ⟨W,hW,hw,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
    simp only [IdealSheafData.stalk_eq_map_germ _ _ ⟨W,hW⟩ hw, Scheme.IdealSheafData.ideal_sup]
    exact Ideal.map_sup _ _ _
  have : IsIso (U.ι.stalkMap y) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 y
  rw [Ideal.span_insert, stalk_ratioOn, stalk_ratioOn, ← Ideal.map_sup, ← hs, hm,
    map_maximalIdeal_of_surjective _ (ConcreteCategory.bijective_of_isIso _).surjective]

#print axioms complementary_parameter
#print axioms transverse_parameters
end HartshorneC.OddSplit
