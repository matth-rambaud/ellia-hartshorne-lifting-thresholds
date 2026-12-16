module
public import HartshorneC.OddPencilBase
public import HartshorneC.PinchOddReciprocal

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.Divisors
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L] (t s : Γ(L,⊤))
variable [IsAlgClosed k] [SmoothOfRelativeDimension 2 f]
theorem good_near_infinity (x : X) (hx : IsClosed ({x} : Set X))
    (ht : x ∈ (AlgebraicGeometry.zeroScheme X L t).support)
    (hs : x ∈ nvOpen L s)
    [SmoothOfRelativeDimension 1 ((AlgebraicGeometry.zeroScheme X L t).subschemeι ≫ f)] :
    ∃ V : X.Opens, x ∈ V ∧ V ⊓ nvOpen L t ≤ pencilGood f t s := by
  obtain ⟨z,hz⟩ := complementary_parameter f _ x hx ht
  obtain ⟨A,hA,d,hd⟩ := X.presheaf.exists_germ_eq z
  let U : X.Opens := A ⊓ nvOpen L s
  let y : U.toScheme := ⟨x,hA,hs⟩
  let b := U.topIso.inv (resO (show U ≤ A from inf_le_left) d)
  let a := ratioOn f s t U inf_le_right
  have hb : (U.toScheme.presheaf.Γgerm y).hom b = (U.ι.stalkMap y).hom z := by
    unfold b
    rw [← Stacks.Smooth.opens_ι_appLE_top (W := U)]
    refine (germ_appLE U.ι (le_of_eq U.ι_preimage_self.symm) y trivial y.property _).trans ?_
    apply congrArg (U.ι.stalkMap y).hom
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (show U ≤ A from inf_le_left))
      x y.property d).trans hd
  have : IsIso (U.ι.stalkMap y) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 y
  have hp : Ideal.span {(U.toScheme.presheaf.Γgerm y).hom a,
      (U.toScheme.presheaf.Γgerm y).hom b} = maximalIdeal (U.toScheme.presheaf.stalk y) := by
    have hm := congrArg (Ideal.map (U.ι.stalkMap y).hom) hz
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at hm
    unfold a
    rw [Ideal.span_insert, stalk_ratioOn, hb]
    exact hm.trans (map_maximalIdeal_of_surjective (U.ι.stalkMap y).hom
      (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap y)).surjective)
  have : SmoothOfRelativeDimension 2 (U.ι ≫ f) := SmoothOfRelativeDimension.etale_comp 2 _ _
  obtain ⟨V,hv,hsm⟩ := smooth_lineMap_of_parameters (U.ι ≫ f) a b y (closed_on_open y hx) hp
  refine ⟨U.ι ''ᵁ V, ⟨y,hv,rfl⟩, ?_⟩
  let W := (U.ι ''ᵁ V) ⊓ nvOpen L t
  have i : W ≤ U := by
    rintro _ ⟨⟨z,_,rfl⟩,_⟩
    exact z.property
  obtain ⟨j,hj,hfac⟩ := shrink_chart V (W := W) inf_le_left i
  change SmoothOfRelativeDimension 1 (V.ι ≫ pencil f s t U inf_le_right) at hsm
  have he : SmoothOfRelativeDimension 1 (j ≫ V.ι ≫ pencil f s t U inf_le_right) :=
    SmoothOfRelativeDimension.etale_comp 1 _ _
  rw [← Category.assoc, hfac, pencil_res] at he
  apply le_pencilGood f t s inf_le_right
  refine @smooth_lineMap_of_reciprocal _ _ (W.ι ≫ f) _ _ ?_ he
  rw [ratioOn_mul]
  change W.topIso.inv (div s _ (resT W s)) = 1
  rw [← map_one W.topIso.inv.hom]
  apply congrArg W.topIso.inv
  symm; apply eq_div
  simp
#print axioms good_near_infinity
end HartshorneC.OddSplit
