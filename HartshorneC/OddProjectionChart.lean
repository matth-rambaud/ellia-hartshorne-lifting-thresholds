module
public import HartshorneC.OddPencilExceptional
public import HartshorneC.IncidenceOddProjectionPairs

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem projection_chart (s : Fin 4 → Γ(L,⊤)) (hs : GeneratesStalks s)
    (i : Fin 4) (U : X.Opens) (hU : U ≤ nvCover s i) :
    ∃ (V : (P3 (.of k)).Opens) (q : U.toScheme ⟶ V.toScheme),
      q ≫ V.ι = U.ι ≫ projectionOfSections f s hs ∧
      ∀ j : Fin 4, ∃ a : Γ(V.toScheme,⊤), q.appTop a = ratioOn f (s i) (s j) U hU := by
  let F := projectionOfSections f s hs
  let π := (projectionSpaceIso (.of k)).hom ≫ projectiveSpaceOver.toIntegralAtUniverse 3 (Spec (.of k))
  let g := toProjectiveSpaceAtUniverse s hs
  have hFg : F ≫ π = g := by simp [F, π, g, projectionOfSections]
  let W := Proj.basicOpen (coordGrading 3) (MvPolynomial.X i)
  have hpin : (nvCover s i).ι ≫ g = chartHom s i := ι_toProjectiveSpaceAtUniverse s hs i
  have hpre : nvCover s i ≤ g ⁻¹ᵁ W := nvCover_le_preimage_basicOpen s g i hpin
  let V := π ⁻¹ᵁ W
  have hUV : U ≤ F ⁻¹ᵁ V := by
    change U ≤ (F ≫ π) ⁻¹ᵁ W
    rw [hFg]; exact hU.trans hpre
  have hr : Set.range (U.ι ≫ F) ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨y,rfl⟩
    exact hUV y.property
  let q := IsOpenImmersion.lift V.ι (U.ι ≫ F) hr
  have hq : q ≫ V.ι = U.ι ≫ F := IsOpenImmersion.lift_fac _ _ _
  refine ⟨V,q,hq,fun j => ?_⟩
  let a : Γ(projectiveSpaceAtUniverse 3, W) :=
    (Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom (coordFrac i j)
  have hratio := appLE_coordFrac_chart s g i j hpin
  change g.appLE W (nvCover s i) hpre a = ratio s i j at hratio
  refine ⟨V.topIso.inv (π.appLE W V le_rfl a),?_⟩
  unfold ratioOn
  rw [ratioSectionsLinear_eq_resO_ratio, ← hratio]
  change q.appTop (V.topIso.inv (π.appLE W V le_rfl a)) =
    U.topIso.inv (X.presheaf.map (homOfLE hU).op (g.appLE W (nvCover s i) hpre a))
  have hv : V.ι.appLE V ⊤ (by simp) = V.topIso.inv := Stacks.Smooth.opens_ι_appLE_top
  have hu : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := Stacks.Smooth.opens_ι_appLE_top
  have hqt : q.appLE ⊤ ⊤ le_top = q.appTop := q.appLE_eq_app
  rw [← hv, ← hu, ← hqt, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc (g.appLE _ _ hpre), Scheme.Hom.appLE_map,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have he : (q ≫ V.ι) ≫ π = U.ι ≫ g := by rw [hq, Category.assoc, hFg]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (appLE_congr_hom he _ _ _ _)) a

#print axioms projection_chart
end HartshorneC.OddSplit
