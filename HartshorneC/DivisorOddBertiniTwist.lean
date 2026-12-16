module

public import HartshorneC.OddBertiniPairs
public import HartshorneC.IncidenceOddInterpolation
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Ample Stacks.Bertini Stacks.VeryAmpleFixedTwist
open Stacks.SectionsVanishingOnSubscheme
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule)

namespace HartshorneC

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

/-- Sufficiently high positive multiples of the ample degree split as a fixed
power furnishing vanishing sections and a complementary immersive factor. -/
theorem exists_eventually_immersive_complement_twist
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    (B : X.IdealSheafData) (A H : X.Modules) [IsInvertibleModule X A] [IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p) :
    ∃ (d N : ℕ),
      let H₀ := tensorPowModule X H (d : ℤ)
      (∀ x : X, x ∉ B.support → ∃ a : Γ(H₀, ⊤),
        pullbackGlobalSections B.subschemeι H₀ a = 0 ∧ x ∈ nonvanishingLocus H₀ a) ∧
      ∀ n : ℕ, N ≤ n →
        ∃ (M : X.Modules) (hM : IsInvertibleModule X M),
          @FamilyImmersion X _ f M hM ∧
            Nonempty (M ⊗ H₀ ≅ twistModule X H A ((p * n : ℕ) : ℤ)) := by
  let hA := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨d₀, hd₀⟩ := exists_twist_vanishingSections_nonvanishing_off_support f B H hA
  let d := d₀.toNat
  have hd : d₀ ≤ (d : ℤ) := by dsimp [d]; omega
  obtain ⟨m₀, -, hm₀⟩ := eventually_familyImmersion_tensor f A H hA inferInstance
  refine ⟨d, m₀ + d, hd₀ d hd, fun n hn => ?_⟩
  let m := p * n - d
  have hpn : n ≤ p * n := Nat.le_mul_of_pos_left n hp
  have hm : m₀ ≤ m := by dsimp [m]; omega
  have hmd : (m : ℤ) + (d : ℤ) = ((p * n : ℕ) : ℤ) := by
    exact_mod_cast (show m + d = p * n by dsimp [m]; omega)
  let M := A ⊗ tensorPowModule X H (m : ℤ)
  let hM : IsInvertibleModule X M :=
    AlgebraicGeometry.SheafOfModules.isInvertible_tensor X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A _
  refine ⟨M, hM, hm₀ m hm, ⟨?_⟩⟩
  exact α_ A (tensorPowModule X H (m : ℤ)) (tensorPowModule X H (d : ℤ)) ≪≫
    (Iso.refl A ⊗ᵢ Stacks.AmpleEventualGeneration.tensorPowAdd hmd) ≪≫
    Stacks.AmplePullbackPart1.tensorIsoTensorModules X A _

/-- The actual ample twists used for the Witt obstruction give a generating
proportional-jet system with surjective first jets off the imposed support.
The threshold works for every nowhere-zero prescribed jet on the fixed
subscheme. -/
theorem exists_eventually_completeProportionalJetSystem_twist
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f]
    [HasExt.{0} X.Modules]
    (B : X.IdealSheafData) (A H : X.Modules) [IsInvertibleModule X A] [IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p)
    (x : X) (hx : IsClosed ({x} : Set X)) (hxB : x ∉ B.support) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((p * n : ℕ) : ℤ)
      letI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
        IncidenceGraphTwist.isInvertible_twistModule H A _
      letI : IsInvertibleModule X L := inferInstance
      letI : L.IsCoherent := inferInstance
      ∀ t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤),
        (∀ y : B.subscheme, y ∈ nonvanishingLocus _ t) →
        let D := completeProportionalJetSystem f L B t
        D.Generates ∧ 3 ≤ Nat.card D.basisIndex ∧
          ∀ z : X, IsClosed ({z} : Set X) → z ∉ B.support →
            Function.Surjective (D.evalVector z) := by
  obtain ⟨d,N,hsec,hcomp⟩ := exists_eventually_immersive_complement_twist f B A H hH p hp
  obtain ⟨N',hres⟩ := exists_surjective_pullbackGlobalSections_twist f B.subschemeι A H hH p hp
  refine ⟨max N N', fun n hn => ?_⟩
  dsimp only
  intro t ht
  obtain ⟨s₀,hs₀⟩ := hres n ((le_max_right N N').trans hn) t
  obtain ⟨M,hM,himm,⟨e⟩⟩ := hcomp n ((le_max_left N N').trans hn)
  let L := twistModule X H A ((p * n : ℕ) : ℤ)
  let D := completeProportionalJetSystem f L B t
  have hjet := completeProportionalJetSystem_surjective_evalVector_off_support
    f L M (tensorPowModule X H (d : ℤ)) B t e himm hsec
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  have : Module.Finite k
      (Stacks.ImmersionEvaluationSurjective.evalQuotient D.toBase D.L x) :=
    Module.Finite.of_surjective (D.evalVector x) (hjet x hx hxB)
  have hr := LinearMap.finrank_ker_add_finrank_eq_of_surjective (hjet x hx hxB)
  rw [Stacks.JetFinrank.finrank_evalQuotient_of_isClosed f x hx (smooth_local_dimension 2 f x)] at hr
  refine ⟨completeProportionalJetSystem_generates f L M (tensorPowModule X H (d : ℤ))
    B t ht s₀ hs₀ e himm hsec, ?_, hjet⟩
  rw [D.natCard_basisIndex]
  exact (Nat.le_add_left 3 _).trans (le_of_eq hr)

/-- A member of the proportional system avoiding a nonempty prescribed
subscheme can be normalized to restrict to the exact prescribed jet,
without changing its divisor. -/
theorem exists_normalized_proportionalJetMember
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [L.IsCoherent] [IsInvertibleModule X L]
    (B : X.IdealSheafData) [Nonempty B.subscheme]
    (t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤))
    (v : (completeProportionalJetSystem f L B t).V)
    (havoid : Disjoint (((completeProportionalJetSystem f L B t).divisor v).support : Set X)
      (B.support : Set X)) :
    ∃ s : Γ(L, ⊤), pullbackGlobalSections B.subschemeι L s = t ∧
      AlgebraicGeometry.zeroScheme X L s = (completeProportionalJetSystem f L B t).divisor v := by
  let D := completeSectionFamily f L
  let ρ := restrictionMap k f B L
  let s₀ : Γ(L, ⊤) := v.val
  obtain ⟨y⟩ := ‹Nonempty B.subscheme›
  have hy : B.subschemeι y ∈ (B.support : Set X) := by
    rw [← B.range_subschemeι]
    exact ⟨y,rfl⟩
  have hnot : B.subschemeι y ∉ (AlgebraicGeometry.zeroScheme X L s₀).supportSet := by
    rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
    exact fun h => Set.disjoint_left.mp havoid h hy
  have hρ : ρ v.val ≠ 0 :=
    Stacks.Divisors.ne_zero_of_notMem_supportSet_comap L s₀ B.subschemeι hnot
  obtain ⟨c,hc,he⟩ := exists_rescale_proportionalJets D ρ t v hρ
  refine ⟨D.baseScalar c • s₀, he, ?_⟩
  exact Stacks.Divisors.zeroScheme_smul_of_isUnit L s₀ ((isUnit_iff_ne_zero.mpr hc).map (baseRingHom k f))

#print axioms exists_normalized_proportionalJetMember
#print axioms exists_eventually_completeProportionalJetSystem_twist
#print axioms exists_eventually_immersive_complement_twist

end HartshorneC
