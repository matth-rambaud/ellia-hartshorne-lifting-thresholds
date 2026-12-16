module

public import HartshorneC.DivisorOddBertiniTwist
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.VeryAmpleVanishAtPoint
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Ample Stacks.Bertini Stacks.VeryAmpleFixedTwist
open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct
open Stacks.SectionsVanishingOnSubscheme
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule)

namespace HartshorneC

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

/-- An immersive complementary factor separates two distinct closed points:
multiplying the separating section by one vanishing on the prescribed
subscheme and nonzero at the second point gives a member of the proportional
system with the same separation. -/
theorem completeProportionalJetSystem_separates_closedPoints_off_support
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L M H : X.Modules) [L.IsCoherent] [IsInvertibleModule X L]
    [IsInvertibleModule X M] [IsInvertibleModule X H]
    (B : X.IdealSheafData) (t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤))
    (e : M ⊗ H ≅ L) (hM : FamilyImmersion f M)
    (hH : ∀ x : X, x ∉ B.support → ∃ a : Γ(H, ⊤),
      pullbackGlobalSections B.subschemeι H a = 0 ∧ x ∈ nonvanishingLocus H a)
    (x y : X) (hx : IsClosed ({x} : Set X)) (hxy : x ≠ y) (hyB : y ∉ B.support) :
    let D := completeProportionalJetSystem f L B t
    ∃ v : D.V, x ∉ nonvanishingLocus L (D.sectionOf v) ∧
      y ∈ nonvanishingLocus L (D.sectionOf v) := by
  let D := completeSectionFamily f L
  let ρ := restrictionMap k f B L
  have hvery := Stacks.AmpleRelativeFiniteType.isRelativelyVeryAmple_of_hasImmersionTwistOver
    (Stacks.SymGraded.hasFreeBundleTwistOne (Spec (.of k))) f M
    (hasImmersionTwistOver_of_familyImmersion f M (Stacks.AmpleImmersionReduction.twistPullback f) hM)
  obtain ⟨s, hsx, hsy⟩ := exists_globalSection_vanishing_at_rationalPoint f M hvery
    x (fun _ : Unit => y) (isRationalPoint_of_isClosed k f x hx) (fun _ => hxy)
  obtain ⟨a, ha, hay⟩ := hH y hyB
  let b := ((mulRight M (unitOfSection H a)) ≫ e.hom).app ⊤ s
  have hb : pullbackGlobalSections B.subschemeι L b = 0 :=
    pullbackGlobalSections_mulRight_eq_zero B.subschemeι e s a ha
  let t' : globalSections k (B.subschemeι ≫ f) ((Scheme.Modules.pullback B.subschemeι).obj L) := t
  let v : proportionalJets D ρ t :=
    ⟨b, (mem_proportionalJets_iff D ρ t b).mpr ⟨0, (zero_smul k t').trans hb.symm⟩⟩
  refine ⟨v, ?_⟩
  change x ∉ nonvanishingLocus L b ∧ y ∈ nonvanishingLocus L b
  have hlocus : nonvanishingLocus L b = nonvanishingLocus M s ∩ nonvanishingLocus H a := by
    change nonvanishingLocus L (e.hom.app ⊤ ((mulRight M (unitOfSection H a)).app ⊤ s)) = _
    rw [nonvanishingLocus_congr]
    have h := nonvanishingLocus_unitMul (unitOfSection M s) (unitOfSection H a)
    rw [globalSection_unitMul, globalSection_unitOfSection, globalSection_unitOfSection] at h
    exact h
  rw [hlocus]
  exact ⟨fun h => hsx h.1, ⟨hsy (), hay⟩⟩

/-- The actual high twists of the fixed class separate closed pairs off
the support of the prescribed-jet subscheme. The degree bound is uniform
in the prescribed jet and in the two points. -/
theorem exists_eventually_completeProportionalJetSystem_twist_separates
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (B : X.IdealSheafData)
    (A H : X.Modules) [IsInvertibleModule X A] [IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((p * n : ℕ) : ℤ)
      letI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
        IncidenceGraphTwist.isInvertible_twistModule H A _
      letI : IsInvertibleModule X L := inferInstance
      letI : L.IsCoherent := inferInstance
      ∀ t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤),
        let D := completeProportionalJetSystem f L B t
        ∀ x y : X, IsClosed ({x} : Set X) → x ≠ y → y ∉ B.support →
          ∃ v : D.V, x ∉ nonvanishingLocus L (D.sectionOf v) ∧
            y ∈ nonvanishingLocus L (D.sectionOf v) := by
  obtain ⟨d,N,hsec,hcomp⟩ := exists_eventually_immersive_complement_twist f B A H hH p hp
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  intro t x y hx hxy hyB
  obtain ⟨M,hM,himm,⟨e⟩⟩ := hcomp n hn
  exact completeProportionalJetSystem_separates_closedPoints_off_support
    f (twistModule X H A ((p * n : ℕ) : ℤ)) M _ B t e himm hsec x y hx hxy hyB

#print axioms exists_eventually_completeProportionalJetSystem_twist_separates
#print axioms completeProportionalJetSystem_separates_closedPoints_off_support

end HartshorneC
