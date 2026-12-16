module

public import HartshorneC.IncidenceBertiniIntersectionNodes
public import StacksFrontier.AlgebraicGeometry.Flatness.StalkIdealSheaf

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HartshorneC

variable {k : Type} [Field k]

/-- Two closed branches whose intersection is a rational point have stalk
ideals summing to the maximal ideal at that point. -/
theorem node_stalk_kernels_sup_eq_maximalIdeal {X A B : Scheme}
    {a : A ⟶ X} {b : B ⟶ X} [IsClosedImmersion a] [IsClosedImmersion b]
    {s : Spec (.of k) ⟶ A} {t : Spec (.of k) ⟶ B} (h : IsPullback s t a b) :
    let c : Spec (.of k) := IsLocalRing.closedPoint k
    let e : b (t c) = a (s c) := congrArg (fun m : Spec (.of k) ⟶ X => m c) h.w.symm
    RingHom.ker (b.stalkMap (t c)).hom ⊔
      RingHom.ker ((X.presheaf.stalkCongr (Inseparable.of_eq e)).hom ≫ a.stalkMap (s c)).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (b (t c))) := by
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  let e : b (t c) = a (s c) := congrArg (fun m : Spec (.of k) ⟶ X => m c) h.w.symm
  let ψ := (X.presheaf.stalkCongr (Inseparable.of_eq e)).hom ≫ a.stalkMap (s c)
  have hψ : Function.Surjective ψ.hom :=
    (a.stalkMap_surjective (s c)).comp
      (ConcreteCategory.bijective_of_isIso (X.presheaf.stalkCongr (Inseparable.of_eq e)).hom).surjective
  have hker : RingHom.ker (s.stalkMap c).hom =
      Ideal.map ψ.hom (RingHom.ker (b.stalkMap (t c)).hom) :=
    Stacks.Flatness.ker_stalkMap_of_isPullback h c e
  have heq : (t ≫ b).stalkMap c = ψ ≫ s.stalkMap c := by
    change (t ≫ b).stalkMap c =
      ((X.presheaf.stalkCongr (Inseparable.of_eq e)).hom ≫ a.stalkMap (s c)) ≫ s.stalkMap c
    rw [Category.assoc, ← Scheme.Hom.stalkMap_comp]
    exact Scheme.Hom.stalkMap_congr_hom (t ≫ b) (s ≫ a) h.w.symm c
  have hsup := congrArg (Ideal.comap ψ.hom) hker
  rw [RingHom.comap_ker, Ideal.comap_map_of_surjective _ hψ] at hsup
  change RingHom.ker (ψ ≫ s.stalkMap c).hom =
    RingHom.ker (b.stalkMap (t c)).hom ⊔ RingHom.ker ψ.hom at hsup
  rw [← heq] at hsup
  have : IsClosedImmersion t := MorphismProperty.of_isPullback h inferInstance
  let f := (t ≫ b).stalkMap c
  let E := (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv
  have hf : Function.Surjective (E.toRingHom.comp f.hom) :=
    E.surjective.comp ((t ≫ b).stalkMap_surjective c)
  have hmax : (RingHom.ker (E.toRingHom.comp f.hom)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hf (K := ⊥) (H := Ideal.bot_isMaximal)
  rw [RingHom.ker_equiv_comp] at hmax
  exact hsup.symm.trans (IsLocalRing.eq_maximalIdeal hmax)

end HartshorneC
