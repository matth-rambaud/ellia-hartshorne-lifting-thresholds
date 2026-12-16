module
public import HartshorneC.OddPairCurve

/-! Connectedness and normalization of the selected member. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini Stacks.Ample
open Stacks.Divisors Stacks.ProjectiveFromSections Stacks.VeryAmpleFixedTwist
open Stacks.SectionsVanishingOnSubscheme
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule)
open MonoidalCategory
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
  (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f] [HasExt.{0} X.Modules]

theorem high_embedded_twist (B : X.IdealSheafData)
    (hz : (B.support : Set X).Finite) (hzc : ∀ z ∈ B.support, IsClosed ({z} : Set X))
    (x : X) (hx : IsClosed ({x} : Set X)) (hxB : x ∉ B.support)
    (F : X ⟶ P3 (.of k)) [IsFinite F] (hF : F ≫ structureMap (.of k) = f)
    (hbranch : SheafOfModules.supp (Limits.cokernel
      (projectionDifferential F (structureMap (.of k)))) ⊆ B.support)
    (hdim : topologicalKrullDim (projectionPairOpen F).toScheme ≤ 1)
    (A H : X.Modules) [IsInvertibleModule X A] [IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((p * n : ℕ) : ℤ)
      letI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
        IncidenceGraphTwist.isInvertible_twistModule H A _
      ∀ t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤),
        (∀ y : B.subscheme, y ∈ nonvanishingLocus _ t) →
        ∃ s : Γ(L, ⊤), s ≠ 0 ∧ pullbackGlobalSections B.subschemeι L s = t ∧
          let C := AlgebraicGeometry.zeroScheme X L s
          IsIntegral C.subscheme ∧ Smooth (C.subschemeι ≫ f) ∧ IsClosedImmersion (C.subschemeι ≫ F) := by
  obtain ⟨N,hN⟩ := exists_eventually_completeProportionalJetSystem_twist f B A H hH p hp x hx hxB
  obtain ⟨M,hM⟩ := exists_eventually_completeProportionalJetSystem_twist_separates f B A H hH p hp
  obtain ⟨R,-,hR⟩ := eventually_familyImmersion_tensor f A H
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH) inferInstance
  refine ⟨max (max N M) R, fun n hn => ?_⟩
  let L := twistModule X H A ((p * n : ℕ) : ℤ)
  have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    IncidenceGraphTwist.isInvertible_twistModule H A _
  have : IsInvertibleModule X L := inferInstance
  have : L.IsCoherent := inferInstance
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  have hpn : n ≤ p * n := Nat.le_mul_of_pos_left n hp
  have ha : Scheme.Modules.IsAmple X L := by
    let T := A ⊗ tensorPowModule X H ((p * n : ℕ) : ℤ)
    have : IsInvertibleModule X T := AlgebraicGeometry.SheafOfModules.isInvertible_tensor X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A _
    exact Scheme.Modules.isAmple_of_iso (Stacks.AmplePullbackPart1.tensorIsoTensorModules X A _)
      (ample_of_family f T (hR (p*n) (by omega)))
  dsimp only
  intro t ht
  let D := completeProportionalJetSystem f L B t
  obtain ⟨hg,hr,hjet⟩ := hN n (by omega) t ht
  obtain ⟨c,hne,hs,hdis,hcl⟩ := smooth_embedded_member_of_separation D hg x B.support hz hzc
    hr hjet F hF hbranch hdim (hM n (by omega) t)
  let v := ∑ i, c i • D.basis i
  have hi := integral_member D ha v hne hs
  obtain ⟨s,hns,hst,he⟩ := normalized_member f L B t v hne hdis
  refine ⟨s,hns,hst,?_⟩
  rw [he]
  exact ⟨hi,hs,hcl⟩
#print axioms high_embedded_twist
end HartshorneC.OddSplit
