module

public import HartshorneC.DivisorOddBertini
public import HartshorneC.PinchCurveBertini
public import StacksFrontier.AlgebraicGeometry.SectionTensorFormula.GermSpan
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemFiniteness
public import StacksFrontier.AlgebraicGeometry.TensorSectionNonvanishing.Basic
public import StacksFrontier.AlgebraicGeometry.ProductFamilyTwist.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory
open Stacks.Bertini Stacks.ImmersionEvaluationSurjective Stacks.LinearSubspace

namespace HartshorneC

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

/-- A morphism surjective on the stalk carries a family separating first jets to
a family separating first jets at the same point. -/
theorem surjective_evalCoord_app_of_surjStalk
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {x : X}
    {M N : X.Modules} (φ : M ⟶ N)
    (hφ : Function.Surjective (Stacks.ModuleStalk.map φ x))
    {m : ℕ} (s : Fin (m + 1) → Γ(M, ⊤))
    (hs : Function.Surjective (evalCoord s f x)) :
    Function.Surjective (evalCoord (fun i => φ.app ⊤ (s i)) f x) := by
  let g := Stacks.ModuleStalk.map φ x
  have hmap : Submodule.map g (maximalSqSmul M x) ≤ maximalSqSmul N x := by
    change Submodule.map g (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 • ⊤) ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 • ⊤
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hφ]
  let Q := (maximalSqSmul M x).mapQ (maximalSqSmul N x) g
    (Submodule.map_le_iff_le_comap.mp hmap)
  have hQ : Function.Surjective Q := by
    intro z
    obtain ⟨z', rfl⟩ := Submodule.mkQ_surjective (maximalSqSmul N x) z
    obtain ⟨y, rfl⟩ := hφ z'
    exact ⟨(maximalSqSmul M x).mkQ y, rfl⟩
  intro z
  obtain ⟨y, rfl⟩ := hQ z
  obtain ⟨c, rfl⟩ := hs y
  refine ⟨c, ?_⟩
  simp only [evalCoord_apply, evalQuotientMk, Q, Submodule.mapQ_apply, map_sum, map_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Stacks.ModuleStalk.map_apply, Stacks.ModuleStalk.mapFun_Γgerm]

/-- Multiplication by a section of an invertible module preserves first-jet
separation wherever that section is nonzero. -/
theorem surjective_evalCoord_mulSec
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {x : X}
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : Γ(H, ⊤)) (ht : x ∈ Stacks.Ample.nonvanishingLocus H t)
    {m : ℕ} (s : Fin (m + 1) → Γ(M, ⊤))
    (hs : Function.Surjective (evalCoord s f x)) :
    Function.Surjective
      (evalCoord (fun i => (Stacks.SectionTensorFormula.mulSec M H t).app ⊤ (s i)) f x) :=
  surjective_evalCoord_app_of_surjStalk f _ (Stacks.SectionTensorFormula.surjStalk_mulSec M H t ht)
    s hs

/-- A surjective first-jet evaluation at a closed point gives a matrix of
independent conditions indexed by one more than the local dimension. -/
theorem exists_evalMatrix_of_surjective_evalVector
    (D : FamilyDivisors.{u, u}) [IsAlgClosed D.k] [Smooth D.toBase]
    {x : D.X} (hx : IsClosed ({x} : Set D.X))
    {n : ℕ} (hdim : topologicalKrullDimAt D.X x = (n : WithBot ℕ∞))
    (hev : Function.Surjective (D.evalVector x)) :
    ∃ M : D.basisIndex → Fin (n + 1) → D.k, Function.Surjective (coeffMap M) ∧
      ∀ c : D.basisIndex → D.k, coeffMap M c = 0 ↔
        D.evalVector x (∑ i, c (ULift.up i) • D.basis i) = 0 := by
  classical
  have : Module.Finite D.k (evalQuotient D.toBase D.L x) :=
    Module.Finite.of_surjective (D.evalVector x) hev
  let b := Module.finBasisOfFinrankEq D.k (evalQuotient D.toBase D.L x)
    (Stacks.JetFinrank.finrank_evalQuotient_of_isClosed D.toBase x hx hdim)
  let e : (D.basisIndex → D.k) ≃ₗ[D.k] D.V :=
    ((LinearEquiv.funCongrLeft D.k D.k (Equiv.ulift : D.basisIndex ≃ _)).symm).trans
      D.basis.equivFun.symm
  let F := b.equivFun.toLinearMap ∘ₗ D.evalVector x ∘ₗ e.toLinearMap
  have he (c : D.basisIndex → D.k) :
      e c = ∑ i, c (ULift.up i) • D.basis i := by
    simp [e, Module.Basis.equivFun_symm_apply]
  refine ⟨fun i j => F (Pi.single i 1) j, ?_, ?_⟩
  · rw [coeffMap_matrix]
    exact b.equivFun.surjective.comp (hev.comp e.surjective)
  · intro c
    rw [coeffMap_matrix]
    change b.equivFun (D.evalVector x (e c)) = 0 ↔ _
    rw [he, map_eq_zero_iff _ b.equivFun.injective]

/-- If the linear system contains a jet-separating family of sections, its
evaluation on first jets is surjective. -/
theorem surjective_evalVector_of_sections
    (D : FamilyDivisors.{u, u}) {x : D.X} {m : ℕ} (v : Fin (m + 1) → D.V)
    (hs : Function.Surjective (evalCoord (fun i => D.sectionOf (v i)) D.toBase x)) :
    Function.Surjective (D.evalVector x) := by
  intro z
  obtain ⟨c, hc⟩ := hs z
  refine ⟨∑ i, c i • v i, ?_⟩
  rw [← hc]
  change evalQuotientMk D.toBase x ((D.L.presheaf.Γgerm x).hom _) = _
  have hsum : D.sectionOf (∑ i, c i • v i) = ∑ i, D.sectionOf (c i • v i) :=
    map_sum D.ψ _ _
  rw [evalCoord_apply, hsum, map_sum]
  exact congrArg (evalQuotientMk D.toBase x) (Finset.sum_congr rfl fun i _ => by
    rw [D.sectionOf_smul, Stacks.ModuleStalk.Γgerm_smul]
    rfl)

/-- Restricting the allowable jet values to the line spanned by a prescribed
jet keeps all the sections in the kernel of restriction. -/
def proportionalJets (D : FamilyDivisors.{u, u}) {J : Type u}
    [AddCommGroup J] [Module D.k J] (ρ : D.V →ₗ[D.k] J) (t : J) : Submodule D.k D.V :=
  (D.k ∙ t).comap ρ

theorem mem_proportionalJets_iff (D : FamilyDivisors.{u, u}) {J : Type u}
    [AddCommGroup J] [Module D.k J] (ρ : D.V →ₗ[D.k] J) (t : J) (v : D.V) :
    v ∈ proportionalJets D ρ t ↔ ∃ c : D.k, c • t = ρ v :=
  Submodule.mem_span_singleton

/-- The projectivized prescription gives the desired jet after rescaling any
member with nonzero restricted jet. -/
theorem exists_rescale_proportionalJets (D : FamilyDivisors.{u, u}) {J : Type u}
    [AddCommGroup J] [Module D.k J] (ρ : D.V →ₗ[D.k] J) (t : J)
    (v : proportionalJets D ρ t) (hv : ρ v ≠ 0) :
    ∃ c : D.k, c ≠ 0 ∧ ρ (c • (v : D.V)) = t := by
  obtain ⟨a, ha⟩ := (mem_proportionalJets_iff D ρ t _).mp v.property
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hv (by simpa using ha.symm)
  exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_smul, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩

/-- The linear system of sections with restriction in the line of the
prescribed jet. A parameter with nonzero restriction can be normalized. -/
abbrev proportionalJetSystem (D : FamilyDivisors.{u, u}) {J : Type u}
    [AddCommGroup J] [Module D.k J] (ρ : D.V →ₗ[D.k] J) (t : J) : FamilyDivisors.{u, u} where
  k := D.k
  V := proportionalJets D ρ t
  X := D.X
  toBase := D.toBase
  L := D.L
  ψ := D.ψ ∘ₗ (proportionalJets D ρ t).subtype
  basis := Module.finBasis D.k (proportionalJets D ρ t)

/-- A family of vanishing sections obtained by multiplying a jet-separating
family by a section nonzero at the point gives surjectivity of first jets
in the proportional-jet system. -/
theorem surjective_evalVector_proportionalJetSystem_of_products
    (D : FamilyDivisors.{u, u}) {J : Type u} [AddCommGroup J] [Module D.k J]
    (ρ : D.V →ₗ[D.k] J) (t : J) {x : D.X}
    (M H : D.X.Modules) [Stacks.Ample.IsInvertibleModule D.X H]
    (a : Γ(H, ⊤)) (ha : x ∈ Stacks.Ample.nonvanishingLocus H a)
    {m : ℕ} (s : Fin (m + 1) → Γ(M, ⊤))
    (hs : Function.Surjective (evalCoord s D.toBase x))
    (e : M ⊗ H ≅ D.L)
    (v : Fin (m + 1) → D.V) (hv : ∀ i, ρ (v i) = 0)
    (hprod : ∀ i, D.sectionOf (v i) =
      ((Stacks.SectionTensorFormula.mulSec M H a) ≫ e.hom).app ⊤ (s i)) :
    Function.Surjective ((proportionalJetSystem D ρ t).evalVector x) := by
  let w : Fin (m + 1) → proportionalJets D ρ t :=
    fun i => ⟨v i, (mem_proportionalJets_iff D ρ t (v i)).mpr ⟨0, by simp [hv]⟩⟩
  apply surjective_evalVector_of_sections (proportionalJetSystem D ρ t) w
  change Function.Surjective (evalCoord (fun i => D.sectionOf (v i)) D.toBase x)
  simp only [hprod]
  change Function.Surjective (evalCoord
    (fun i => e.hom.app ⊤ ((Stacks.SectionTensorFormula.mulSec M H a).app ⊤ (s i))) D.toBase x)
  apply surjective_evalCoord_app_of_surjStalk D.toBase e.hom
  · intro z
    obtain ⟨y, hy⟩ := (Stacks.SectionProduct.mapFun_bijective_of_isIso e.hom x).surjective z
    exact ⟨y, (Stacks.ModuleStalk.map_apply e.hom x y).trans hy⟩
  · exact surjective_evalCoord_mulSec D.toBase M H a ha s hs

/-- The generating coordinates of a pinned projective immersion separate first
jets at every closed point over an algebraically closed field. -/
theorem exists_surjective_evalCoord_of_familyImmersion
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.VeryAmpleFixedTwist.FamilyImmersion f L) :
    ∃ (m : ℕ) (s : Fin (m + 1) → Γ(L, ⊤)),
      ∀ x : X, IsClosed ({x} : Set X) → Function.Surjective (evalCoord s f x) := by
  obtain ⟨m, s, hs, himm⟩ := hL
  let D := curveFamily f s
  let b := Pi.basisFun k (Fin (m + 1))
  let p := Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f
  have hp : IsImmersion p := himm p
    (Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _)
    (fun j => Stacks.ProjectiveFromSections.ι_toProjectiveSpaceOver _ _ _ j)
  have he : (fun i => D.sectionOf (b i)) = s := by
    funext i
    rw [show b i = Pi.single i 1 from Pi.basisFun_apply _ _ _]
    exact curveFamily_section_single f s i
  refine ⟨m, s, fun x hx => ?_⟩
  rw [← he]
  exact D.surjective_evalQuotient_of_isClosed (curveFamily_immersive f hs hp m b) hx

open Stacks.Ample Stacks.SectionsVanishingOnSubscheme
open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct

/-- A fixed sufficiently high ample power supplies a vanishing section nonzero
at any chosen point off the support of the prescribed-jet subscheme. -/
theorem exists_twist_vanishingSections_nonvanishing_off_support
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (B : X.IdealSheafData) (H : X.Modules) [IsInvertibleModule X H]
    (hH : Stacks.Ample.IsAmple X H) :
    ∃ d : ℤ, ∀ e : ℤ, d ≤ e → ∀ x : X, x ∉ B.support →
      ∃ s : Γ(tensorPowModule X H e, ⊤),
        pullbackGlobalSections B.subschemeι (tensorPowModule X H e) s = 0 ∧
        x ∈ nonvanishingLocus (tensorPowModule X H e) s := by
  obtain ⟨d, hd⟩ := exists_bound_generatesOffSupport k f B H hH
  refine ⟨d, fun e he x hx => ?_⟩
  let L := tensorPowModule X H e
  let v : vanishingSections k f B H e → Γ(L, ⊤) := fun s => s.val
  obtain ⟨i, hi⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top L v x
    (hd e he x hx)
  exact ⟨v i, (mem_vanishingSections_iff k f B H e (v i)).mp i.property, hi⟩

/-- Multiplying by a section that restricts to zero gives a product that
restricts to zero, including after identifying its line bundle by an isomorphism. -/
theorem pullbackGlobalSections_mulRight_eq_zero
    {X Y : Scheme.{u}} (g : Y ⟶ X) {M H L : X.Modules}
    (e : M ⊗ H ≅ L) (s : Γ(M, ⊤)) (a : Γ(H, ⊤))
    (ha : pullbackGlobalSections g H a = 0) :
    pullbackGlobalSections g L ((mulRight M (unitOfSection H a) ≫ e.hom).app ⊤ s) = 0 := by
  have heq : (mulRight M (unitOfSection H a)).app ⊤ s =
      (mulLeft (unitOfSection M s) H).app ⊤ a := by
    rw [← globalSection_unitOfSection M s]
    change globalSection X _ (unitMul (unitOfSection M s) (unitOfSection H a)) = _
    rw [unitMul_eq_mulLeft, globalSection_comp, globalSection_unitOfSection]
    simp only [globalSection_unitOfSection]
  change pullbackGlobalSections g L (e.hom.app ⊤
    ((mulRight M (unitOfSection H a)).app ⊤ s)) = 0
  rw [heq]
  change pullbackGlobalSections g L ((mulLeft (unitOfSection M s) H ≫ e.hom).app ⊤ a) = 0
  rw [Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality, ha,
    map_zero]

/-- Vanishing sections of one fixed ample power and an immersive family on
the complementary factor suffice to obtain surjectivity of first jets at
every closed point outside the support of the prescribed-jet subscheme. -/
theorem surjective_evalVector_proportionalJetSystem_off_support
    (D : FamilyDivisors.{u, u}) [IsAlgClosed D.k] [LocallyOfFiniteType D.toBase]
    {J : Type u} [AddCommGroup J] [Module D.k J]
    (ρ : D.V →ₗ[D.k] J) (t : J) (B : D.X.IdealSheafData)
    (hρ : ∀ v, pullbackGlobalSections B.subschemeι D.L (D.sectionOf v) = 0 → ρ v = 0)
    (hfull : Function.Surjective D.sectionOf)
    (M H : D.X.Modules) [IsInvertibleModule D.X H]
    (e : M ⊗ H ≅ D.L)
    (hgen : ∀ x : D.X, x ∉ B.support → ∃ a : Γ(H, ⊤),
      pullbackGlobalSections B.subschemeι H a = 0 ∧ x ∈ nonvanishingLocus H a)
    {m : ℕ} (s : Fin (m + 1) → Γ(M, ⊤))
    (hs : ∀ x : D.X, IsClosed ({x} : Set D.X) →
      Function.Surjective (evalCoord s D.toBase x))
    {x : D.X} (hx : IsClosed ({x} : Set D.X)) (hxB : x ∉ B.support) :
    Function.Surjective ((proportionalJetSystem D ρ t).evalVector x) := by
  obtain ⟨a, ha, hanv⟩ := hgen x hxB
  let φ := mulRight M (unitOfSection H a) ≫ e.hom
  choose v hv using fun i => hfull (φ.app ⊤ (s i))
  have hzero (i) : ρ (v i) = 0 :=
    hρ _ (by rw [hv]; exact pullbackGlobalSections_mulRight_eq_zero B.subschemeι e (s i) a ha)
  let w : Fin (m + 1) → proportionalJets D ρ t :=
    fun i => ⟨v i, (mem_proportionalJets_iff D ρ t (v i)).mpr ⟨0, by simp [hzero]⟩⟩
  apply surjective_evalVector_of_sections (proportionalJetSystem D ρ t) w
  change Function.Surjective (evalCoord (fun i => D.sectionOf (v i)) D.toBase x)
  simp only [hv]
  apply surjective_evalCoord_app_of_surjStalk D.toBase φ _ s (hs x hx)
  have hmul := surjStalk_mulRight M (unitOfSection H a) x (by simpa using hanv)
  have he := (mapFun_bijective_of_isIso e.hom x).surjective
  intro z
  obtain ⟨y, hy⟩ := he z
  obtain ⟨w, hw⟩ := hmul y
  exact ⟨w, by rw [Stacks.ModuleStalk.map_apply, Stacks.ModuleStalk.mapFun_comp, hw, hy]⟩

/-- The complete linear system of an invertible module on a proper scheme
over a field. -/
abbrev completeSectionFamily {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules) [L.IsCoherent]
    [IsInvertibleModule X L] : FamilyDivisors.{u, u} where
  k := k
  V := globalSections k f L
  X := X
  toBase := f
  L := L
  ψ := LinearMap.id
  basis := Module.finBasis k (globalSections k f L)

/-- The complete system whose sections restrict to multiples of a prescribed
jet on a fixed closed subscheme. -/
abbrev completeProportionalJetSystem {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules) [L.IsCoherent]
    [IsInvertibleModule X L] (B : X.IdealSheafData)
    (t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤)) : FamilyDivisors.{u, u} :=
  proportionalJetSystem (completeSectionFamily f L) (restrictionMap k f B L) t

/-- An immersive complementary factor and a fixed ample factor with enough
vanishing sections give a complete proportional-jet system with surjective
first-jet evaluation at every closed point off the prescribed support. -/
theorem completeProportionalJetSystem_surjective_evalVector_off_support
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L M H : X.Modules) [L.IsCoherent] [IsInvertibleModule X L]
    [IsInvertibleModule X M] [IsInvertibleModule X H]
    (B : X.IdealSheafData) (t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤))
    (e : M ⊗ H ≅ L) (hM : Stacks.VeryAmpleFixedTwist.FamilyImmersion f M)
    (hH : ∀ x : X, x ∉ B.support → ∃ a : Γ(H, ⊤),
      pullbackGlobalSections B.subschemeι H a = 0 ∧ x ∈ nonvanishingLocus H a) :
    ∀ x : X, IsClosed ({x} : Set X) → x ∉ B.support →
      Function.Surjective ((completeProportionalJetSystem f L B t).evalVector x) := by
  obtain ⟨m, s, hs⟩ := exists_surjective_evalCoord_of_familyImmersion f M hM
  intro x hx hxB
  exact surjective_evalVector_proportionalJetSystem_off_support
    (completeSectionFamily f L) (restrictionMap k f B L) t B
    (fun _ hz => hz) Function.surjective_id M H e hH s hs hx hxB

/-- The prescribed jet generates along its support if it is nowhere zero
there. Away from the support, the products used for jet separation generate
the stalks of the complete proportional-jet system. -/
theorem completeProportionalJetSystem_generates
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L M H : X.Modules) [L.IsCoherent] [IsInvertibleModule X L]
    [IsInvertibleModule X M] [IsInvertibleModule X H]
    (B : X.IdealSheafData) (t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤))
    (ht : ∀ y : B.subscheme, y ∈ nonvanishingLocus _ t)
    (s₀ : Γ(L, ⊤)) (hs₀ : pullbackGlobalSections B.subschemeι L s₀ = t)
    (e : M ⊗ H ≅ L) (hM : Stacks.VeryAmpleFixedTwist.FamilyImmersion f M)
    (hH : ∀ x : X, x ∉ B.support → ∃ a : Γ(H, ⊤),
      pullbackGlobalSections B.subschemeι H a = 0 ∧ x ∈ nonvanishingLocus H a) :
    (completeProportionalJetSystem f L B t).Generates := by
  let D := completeSectionFamily f L
  let ρ := restrictionMap k f B L
  let t' : globalSections k (B.subschemeι ≫ f) ((Scheme.Modules.pullback B.subschemeι).obj L) := t
  obtain ⟨m, s, hgen, _⟩ := hM
  apply Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem
  intro x
  by_cases hx : x ∈ B.support
  · have hxr : x ∈ Set.range B.subschemeι.base := B.range_subschemeι.symm ▸ hx
    obtain ⟨y, rfl⟩ := hxr
    let v : proportionalJets D ρ t :=
      ⟨s₀, (mem_proportionalJets_iff D ρ t s₀).mpr ⟨1, (one_smul k t').trans hs₀.symm⟩⟩
    refine ⟨v, ?_⟩
    change B.subschemeι y ∈ nonvanishingLocus L s₀
    have h := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
      B.subschemeι L s₀
    rw [hs₀] at h
    change y ∈ B.subschemeι.base ⁻¹' nonvanishingLocus L s₀
    rw [h]
    exact ht y
  · obtain ⟨a, ha, hanv⟩ := hH x hx
    obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks s hgen x
    let b := ((mulRight M (unitOfSection H a)) ≫ e.hom).app ⊤ (s i)
    have hb : pullbackGlobalSections B.subschemeι L b = 0 :=
      pullbackGlobalSections_mulRight_eq_zero B.subschemeι e (s i) a ha
    let v : proportionalJets D ρ t :=
      ⟨b, (mem_proportionalJets_iff D ρ t b).mpr ⟨0, (zero_smul k t').trans hb.symm⟩⟩
    refine ⟨v, ?_⟩
    change x ∈ nonvanishingLocus L (e.hom.app ⊤ ((mulRight M (unitOfSection H a)).app ⊤ (s i)))
    rw [nonvanishingLocus_congr]
    have h := nonvanishingLocus_unitMul (unitOfSection M (s i)) (unitOfSection H a)
    rw [globalSection_unitMul, globalSection_unitOfSection, globalSection_unitOfSection] at h
    change x ∈ nonvanishingLocus (M ⊗ H) (mulSec M (unitOfSection H a) (s i))
    rw [h]
    exact ⟨hi, hanv⟩

#print axioms completeProportionalJetSystem_generates
#print axioms completeProportionalJetSystem_surjective_evalVector_off_support
#print axioms surjective_evalVector_proportionalJetSystem_off_support
#print axioms exists_twist_vanishingSections_nonvanishing_off_support
#print axioms pullbackGlobalSections_mulRight_eq_zero
#print axioms exists_surjective_evalCoord_of_familyImmersion
#print axioms surjective_evalVector_proportionalJetSystem_of_products
#print axioms surjective_evalVector_of_sections
#print axioms exists_rescale_proportionalJets
#print axioms surjective_evalCoord_mulSec
#print axioms exists_evalMatrix_of_surjective_evalVector

end HartshorneC
