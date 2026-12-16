module
public import HartshorneC.OddProjectionChart
open AlgebraicGeometry.Scheme.Hom Stacks.RelativeDifferentialStalkMap

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem simpleAt_of_unramified (F : X ⟶ Y) [LocallyOfFiniteType F] (x : X)
    (hu : UnramifiedAt F x) : SimpleAt F x := by
  classical
  let : Algebra (Y.presheaf.stalk (F x)) (X.presheaf.stalk x) := (F.stalkMap x).hom.toAlgebra
  have he : Algebra.FormallyUnramified (Y.presheaf.stalk (F x)) (X.presheaf.stalk x) :=
    (unramifiedAt_iff_formallyUnramified_stalkMap F x).mp hu
  rw [Algebra.formallyUnramified_iff] at he
  intro a ha
  exact Module.mem_annihilator.mpr fun w => Subsingleton.elim _ _

theorem simpleAt_through_chart {S T : Scheme} (q : X ⟶ T) (j : T ⟶ Y) [IsOpenImmersion j]
    (h : T ⟶ S) (a b : Γ(T,⊤)) (F : X ⟶ Y) (g : X ⟶ S)
    (hF : q ≫ j = F) (hg : q ≫ h = g)
    [IsInvertibleModule X (relativeDifferentials g)]
    (I : X.IdealSheafData)
    (hI : I = AlgebraicGeometry.zeroScheme X (relativeDifferentials g)
      ((universalRelativeDerivation g).d (q.appTop a)) ⊔ AlgebraicGeometry.zeroScheme X
        (relativeDifferentials g) ((universalRelativeDerivation g).d (q.appTop b)))
    [IsReduced I.subscheme] (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X))
    (x : X) : SimpleAt F x := by
  subst F g
  have : IsIso (j.stalkMap (q x)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion j)).2 _
  let ρ := h.stalkMap (q x) ≫ inv (j.stalkMap (q x))
  have hr (c : Γ(T,⊤)) : (X.presheaf.Γgerm x).hom (q.appTop c) ∈
      Set.range ((q ≫ j).stalkMap x).hom := by
    rw [Scheme.Hom.stalkMap_comp]
    obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso (j.stalkMap (q x))).surjective
      ((T.presheaf.Γgerm (q x)).hom c)
    refine ⟨z,?_⟩
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
    exact (congrArg (q.stalkMap x).hom hz).trans (q.germ_stalkMap_apply ⊤ x trivial c)
  refine simpleAt_of_derivative_cut _ _ _ _ I hI hclosed x ρ.hom ?_ (hr a) (hr b)
  rw [← CommRingCat.hom_comp, Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
  simp [ρ]

theorem simpleAt_projection_of_derivative_cut (s : Fin 4 → Γ(L,⊤)) (hs : GeneratesStalks s)
    (U : X.Opens) (hU : U ≤ nvCover s 0)
    (g : U.toScheme ⟶ line (Spec (.of k))) (hg : g = pencil f (s 0) (s 1) U hU)
    [IsInvertibleModule U.toScheme (relativeDifferentials g)]
    (hcut : let I (i : Fin 4) := AlgebraicGeometry.zeroScheme U.toScheme (relativeDifferentials g)
              ((universalRelativeDerivation g).d (ratioOn f (s 0) (s i) U hU))
            SmoothOfRelativeDimension 0 (((I 3).comap (I 2).subschemeι).subschemeι ≫
              (I 2).subschemeι ≫ g ≫ (line (Spec (.of k)) ↘ Spec (.of k))))
    (x : X) (hx : x ∈ U) : SimpleAt (projectionOfSections f s hs) x := by
  let I (i : Fin 4) := AlgebraicGeometry.zeroScheme U.toScheme (relativeDifferentials g)
    ((universalRelativeDerivation g).d (ratioOn f (s 0) (s i) U hU))
  let p := line (Spec (.of k)) ↘ Spec (.of k)
  obtain ⟨hred,hc⟩ := reduced_of_iterated_cut (g ≫ p) (I 2) (I 3) hcut
  obtain ⟨V,q,hq,hr⟩ := projection_chart f s hs 0 U hU
  obtain ⟨a,ha⟩ := hr 1
  obtain ⟨b,hb⟩ := hr 2
  obtain ⟨c,hc'⟩ := hr 3
  let h := lineMap (V.ι ≫ structureMap (.of k)) a
  have he : q ≫ h = g := by
    rw [hg]
    unfold h pencil lineMap
    rw [AffineSpace.comp_homOfVector, ← Category.assoc, hq, Category.assoc, projectionOfSections_structure]
    simp only [Function.comp_def, ha]
  exact simpleAt_of_open U.ι _ (⟨x,hx⟩ : U.toScheme)
    (simpleAt_through_chart q V.ι h b c _ g hq he (I 2 ⊔ I 3)
      (by rw [hb,hc']) hc _)
#print axioms simpleAt_of_unramified
#print axioms simpleAt_projection_of_derivative_cut
end HartshorneC.OddSplit
