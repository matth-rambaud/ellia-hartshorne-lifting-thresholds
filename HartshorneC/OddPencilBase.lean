module
public import HartshorneC.OddPencilGood
public import HartshorneC.PinchOddRatio

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.Divisors
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L] (t s : Γ(L,⊤))

theorem shrink_chart {U : X.Opens} (V : U.toScheme.Opens) {W : X.Opens}
    (h : W ≤ U.ι ''ᵁ V) (i : W ≤ U) :
    ∃ j : W.toScheme ⟶ V.toScheme, IsOpenImmersion j ∧ j ≫ V.ι = X.homOfLE i := by
  have hr : Set.range (X.homOfLE i) ⊆ Set.range V.ι := by
    rintro _ ⟨y,rfl⟩
    rw [V.range_ι]
    obtain ⟨z,hz,he⟩ := h y.property
    have hh : z = X.homOfLE i y := by
      apply U.ι.isOpenEmbedding.injective
      change U.ι z = (X.homOfLE i ≫ U.ι) y
      rw [Scheme.homOfLE_ι]
      exact he
    exact hh ▸ hz
  exact ⟨IsOpenImmersion.lift V.ι _ hr, inferInstance, IsOpenImmersion.lift_fac _ _ _⟩

theorem closed_on_open {U : X.Opens} (y : U.toScheme)
    (h : IsClosed ({U.ι y} : Set X)) : IsClosed ({y} : Set U.toScheme) := by
  have he : U.ι ⁻¹' {U.ι y} = {y} := by ext z; exact U.ι.isOpenEmbedding.injective.eq_iff
  exact he ▸ h.preimage U.ι.continuous

variable [IsAlgClosed k] [SmoothOfRelativeDimension 2 f]
theorem good_near_base (b : Γ(L,⊤)) (x : X) (hx : IsClosed ({x} : Set X))
    (hxb : x ∈ nvOpen L b)
    (ht : x ∈ (AlgebraicGeometry.zeroScheme X L t).support)
    (hs : x ∈ (AlgebraicGeometry.zeroScheme X L s).support)
    (hcut : let C := AlgebraicGeometry.zeroScheme X L t
            let D := AlgebraicGeometry.zeroScheme X L s
            SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) :
    ∃ V : X.Opens, x ∈ V ∧ V ⊓ nvOpen L t ≤ pencilGood f t s := by
  let U := nvOpen L b
  let y : U.toScheme := ⟨x,hxb⟩
  have hy := closed_on_open y hx
  have : SmoothOfRelativeDimension 2 (U.ι ≫ f) := SmoothOfRelativeDimension.etale_comp 2 _ _
  have hp := transverse_parameters f b t s (U := U) le_rfl y ht hs hcut
  rw [Set.pair_comm] at hp
  let g := lineMap (pencil f b s U le_rfl) (ratioOn f b t U le_rfl)
  have he : EtaleAt g y := etale_lineMap_of_parameters _ _ _ _ hy hp
  obtain ⟨V,-,hv,het⟩ := exists_isAffineOpen_etale_comp_ι_of_etaleAt g y he
  refine ⟨U.ι ''ᵁ V, ⟨y,hv,rfl⟩, ?_⟩
  let W := (U.ι ''ᵁ V) ⊓ nvOpen L t
  have i : W ≤ U := by
    rintro _ ⟨⟨z,_,rfl⟩,_⟩
    exact z.property
  obtain ⟨j,hj,hfac⟩ := shrink_chart V (W := W) inf_le_left i
  have he' : Etale (j ≫ V.ι ≫ g) := inferInstance
  rw [← Category.assoc, hfac] at he'
  unfold g lineMap at he'
  rw [AffineSpace.comp_homOfVector, pencil_res] at he'
  simp only [Function.comp_def, ratioOn_res] at he'
  apply le_pencilGood f t s inf_le_right
  exact @smooth_lineMap_of_ratio_etale_pair k _ _ (W.ι ≫ f) _ _ _ (ratioOn_mul f t s b inf_le_right i)
    (ratioOn_unit f t b inf_le_right i) he'
#print axioms good_near_base
end HartshorneC.OddSplit
