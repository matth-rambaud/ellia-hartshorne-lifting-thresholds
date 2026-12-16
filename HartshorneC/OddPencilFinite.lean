module
public import HartshorneC.OddRamificationIntersection
public import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.MiracleFlatEtale
public import StacksFrontier.AlgebraicGeometry.SectionRingProjMorphism.ToSpecZero

/-! Compactness controls the exceptional set of a pencil with transverse base. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Ample
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] {X : Scheme.{0}}

theorem finite_of_avoids_ample (p : X ⟶ Spec (.of k)) [IsProper p] (M : X.Modules)
    [IsInvertibleModule X M] (hM : IsAmple X M) (s : Γ(M, ⊤))
    (Z : Set X) (hc : IsClosed Z) (h : ∀ x ∈ Z, x ∈ nonvanishingLocus M s) :
    Z.Finite := by
  let T := Scheme.IdealSheafData.vanishingIdeal (⟨Z,hc⟩ : Closeds X)
  have he : (T.support : Set X) = Z := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have haff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    M hM (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ p) s
  let ι := T.subschemeι
  have hr : Set.range ι = Z := T.range_subschemeι.trans he
  have htop : ι ⁻¹ᵁ Stacks.NonvanishingOpen.nonvanishingOpen X M s = ⊤ := by
    refine top_le_iff.mp fun y _ => h _ ?_
    rw [← hr]
    exact ⟨y,rfl⟩
  have : IsAffine (⊤ : T.subscheme.Opens).toScheme :=
    (htop ▸ haff.preimage ι : IsAffineOpen (⊤ : T.subscheme.Opens))
  have : IsAffine T.subscheme := IsAffine.of_isIso T.subscheme.topIso.inv
  have : IsFinite (ι ≫ p) :=
    (IsFinite.iff_isProper_and_isAffineHom (f := ι ≫ p)).2 ⟨inferInstance, inferInstance⟩
  have : Finite T.subscheme := Set.finite_univ_iff.mp (by
    simpa using (ι ≫ p).finite_preimage (s := Set.univ) Set.finite_univ)
  rw [← hr]
  exact Set.finite_range _

#print axioms finite_of_avoids_ample
end HartshorneC.OddSplit
