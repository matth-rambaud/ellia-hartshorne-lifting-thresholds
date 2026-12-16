module

public import HartshorneC.ProjectiveModel
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Basic
public import StacksFrontier.AlgebraicGeometry.ProjMapTwistDegreeSection.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.DegreeSectionSurjective

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology Stacks.ProjectiveSpace.Cohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous coordinate ring of the polynomial model of projective three-space. -/
abbrev Poly (R : Type) [CommRing R] := MvPolynomial (Fin 4) R

/-- The graded map reducing the coefficients of a form. -/
abbrev polyRed {A k : Type} [CommRing A] [CommRing k] (red : A →+* k) :=
  polyGradedMap (Fin 4) red

/-- The map of polynomial models induced by reduction of coefficients. -/
abbrev modRed {A k : Type} [CommRing A] [CommRing k] (red : A →+* k) :=
  projModelMap 3 red

/-- The section obtained by restricting a homogeneous form to the embedded scheme. -/
abbrev evalForm {R : Type} [CommRing R] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of R)) {d : ℕ} (q : grading R d) :=
  pullbackGlobalSections i (twistingSheaf (grading R) (d : ℤ)) (degreeSection (grading R) d q)

/-- Evaluation of forms is additive. -/
def evalFormAddHom {R : Type} [CommRing R] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of R)) (d : ℕ) :
    grading R d →+ ((Scheme.Modules.pullback i).obj
      (twistingSheaf (grading R) (d : ℤ))).val.obj (op ⊤) where
  toFun := evalForm i
  map_zero' := by
    change pullbackGlobalSections i (twistingSheaf (grading R) (d : ℤ))
      (degreeSection (grading R) d 0) = 0
    rw [degreeSection_zero]
    exact (pullbackGlobalSections i (twistingSheaf (grading R) (d : ℤ))).hom.map_zero
  map_add' a b := by
    change pullbackGlobalSections i (twistingSheaf (grading R) (d : ℤ))
      (degreeSection (grading R) d (a + b)) = _
    rw [degreeSection_add]
    exact (pullbackGlobalSections i (twistingSheaf (grading R) (d : ℤ))).hom.map_add _ _

/-- Two presentations of the restriction of ambient degree-`d` sections
to an embedded projective scheme. -/
theorem restriction_surjective_iff_polynomial {R : Type} [CommRing R] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of R)) (d : ℕ) :
    Function.Surjective (pullbackGlobalSections i (twistingSheaf (grading R) (d : ℤ))) ↔
      Function.Surjective (fun q : grading R d => evalForm i q) := by
  constructor
  · intro h s
    obtain ⟨t, ht⟩ := h s
    obtain ⟨q, hq⟩ := exists_degreeSection_eq_of_commRing R 3 d t
    exact ⟨q, (congrArg (pullbackGlobalSections i (twistingSheaf (grading R) (d : ℤ))) hq).trans ht⟩
  · intro h s
    obtain ⟨q, hq⟩ := h s
    exact ⟨degreeSection (grading R) d q, hq⟩

/-- Every homogeneous polynomial over the quotient ring lifts in its own degree. -/
theorem homogeneous_reduce_surjective {A k : Type} [CommRing A] [CommRing k]
    (red : A →+* k) (hred : Function.Surjective red) (d : ℕ) :
    Function.Surjective (GradedRingHom.gradedAddHom (polyRed red) d) :=
  Proj.gradedAddHom_surjective_of_surjective (polyRed red) (MvPolynomial.map_surjective red hred) d

/-- A form belongs to the projective ideal precisely when the associated
section vanishes along the closed immersion. -/
theorem mem_projectiveIdeal_iff_restriction_eq_zero {R : Type} [CommRing R] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of R)) [IsClosedImmersion i]
    {d : ℕ} (q : grading R d) :
    (q : Poly R) ∈ idealOfClosedSubscheme (grading R) i ↔
      evalForm i q = 0 := by
  constructor
  · intro h
    have hh := (mem_idealOfClosedSubscheme_iff (grading R) i (q : Poly R)).1 h d
    rwa [show (DirectSum.decompose (grading R) (q : Poly R) d : grading R d) = q from
      Subtype.ext (DirectSum.decompose_of_mem_same (grading R) q.property)] at hh
  · exact mem_idealOfClosedSubscheme (grading R) i d q

open Stacks.AlgebraicGeometry.PullbackUnit
open Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection
open Stacks.AlgebraicGeometry.ProjInclusionDegreeSection (comp_app_of)
open Stacks.ProjectiveChart

/-- Degree-one forms generate the polynomial ring over its degree-zero part. -/
theorem adjoin_degree_one (R : Type) [CommRing R] :
    Algebra.adjoin (grading R 0) (grading R 1 : Set (Poly R)) = ⊤ := by
  apply top_unique
  rw [← Stacks.AlgebraicGeometry.ProjPolyChart.adjoin_range_X_eq_top R 3]
  exact Algebra.adjoin_mono (Set.range_subset_iff.mpr (X_mem_degree_one R))

private def squarePullbackIso {X X₀ P P₀ : Scheme} {i : X ⟶ P} {i₀ : X₀ ⟶ P₀}
    {u : X₀ ⟶ X} {r : P₀ ⟶ P} (h : u ≫ i = i₀ ≫ r)
    {T : P.Modules} {T₀ : P₀.Modules} (e : (Scheme.Modules.pullback r).obj T ≅ T₀) :
    (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback i).obj T) ≅
      (Scheme.Modules.pullback i₀).obj T₀ :=
  (Scheme.Modules.pullbackComp u i).app T ≪≫
    (Scheme.Modules.pullbackCongr h).app T ≪≫
    (Scheme.Modules.pullbackComp i₀ r).symm.app T ≪≫
    (Scheme.Modules.pullback i₀).mapIso e

private theorem squarePullbackIso_section {X X₀ P P₀ : Scheme} {i : X ⟶ P} {i₀ : X₀ ⟶ P₀}
    {u : X₀ ⟶ X} {r : P₀ ⟶ P} (h : u ≫ i = i₀ ≫ r)
    {T : P.Modules} {T₀ : P₀.Modules} (e : (Scheme.Modules.pullback r).obj T ≅ T₀)
    (s : T.val.obj (op ⊤)) (s₀ : T₀.val.obj (op ⊤))
    (he : e.hom.val.app (op ⊤) (pullbackSection r T s) = s₀) :
    (squarePullbackIso h e).hom.val.app (op ⊤)
      (pullbackSection u _ (pullbackSection i T s)) = pullbackSection i₀ T₀ s₀ := by
  have h₁ := pullbackComp_hom_pullbackSection u i T s
  have h₂ := pullbackCongr_hom_pullbackSection h T s
  have h₃ := pullbackComp_inv_pullbackSection i₀ r T s
  have h₄ := (pullback_map_pullbackSection i₀ e.hom (pullbackSection r T s)).trans
    (congrArg (pullbackSection i₀ T₀) he)
  change (((Scheme.Modules.pullbackComp u i).hom.app T ≫
      (Scheme.Modules.pullbackCongr h).hom.app T ≫
      (Scheme.Modules.pullbackComp i₀ r).inv.app T ≫
      (Scheme.Modules.pullback i₀).map e.hom).val.app (op ⊤))
      (pullbackSection u _ (pullbackSection i T s)) = _
  exact (comp_app_of _ _ ⊤ h₁).trans
    ((comp_app_of _ _ ⊤ h₂).trans ((comp_app_of _ _ ⊤ h₃).trans h₄))

private theorem pullbackGlobalSections_eq_pullbackSection {X Y : Scheme}
    (f : X ⟶ Y) (F : Y.Modules) (s : F.val.obj (op ⊤)) :
    pullbackGlobalSections f F s = pullbackSection f F s := by
  let G := (Scheme.Modules.pullback f).obj F
  change G.presheaf.map (𝟙 (op (⊤ : X.Opens))) (pullbackSection f F s) = _
  have hh := G.presheaf.map_id (op (⊤ : X.Opens))
  exact (congrArg (fun g : G.presheaf.obj (op (⊤ : X.Opens)) ⟶ _ =>
    g (pullbackSection f F s)) hh).trans (AddCommGrpCat.id_apply _ _)

section GradedReduction

variable {S B σ τ : Type} [CommRing S] [CommRing B]
  [SetLike σ S] [AddSubgroupClass σ S] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒮 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒮] [GradedRing ℬ]
  (ψ : 𝒮 →+*ᵍ ℬ)
  (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒮).map ψ)
  (hS : Function.Surjective (ψ : S → B))
  (hg : Algebra.adjoin (𝒮 0) (𝒮 1 : Set S) = ⊤)
  {X X₀ : Scheme} {i : X ⟶ AlgebraicGeometry.Proj 𝒮}
  {i₀ : X₀ ⟶ AlgebraicGeometry.Proj ℬ} {u : X₀ ⟶ X}
  (h : u ≫ i = i₀ ≫ AlgebraicGeometry.Proj.map ψ hψ)

private def gradedSquareTwistIso (d : ℕ) :=
  squarePullbackIso h (pullbackTwistIso ψ hψ hS hg (d : ℤ))

private theorem gradedSquareTwistIso_degreeSection {d : ℕ} (q : 𝒮 d) :
    (gradedSquareTwistIso ψ hψ hS hg h d).hom.val.app (op ⊤)
      (pullbackSection u _ (pullbackGlobalSections i (twistingSheaf 𝒮 (d : ℤ))
        (degreeSection 𝒮 d q))) =
      pullbackGlobalSections i₀ (twistingSheaf ℬ (d : ℤ))
        (degreeSection ℬ d ⟨ψ q, ψ.map_mem q.property⟩) := by
  let T := twistingSheaf 𝒮 (d : ℤ)
  let T₀ := twistingSheaf ℬ (d : ℤ)
  let s := degreeSection 𝒮 d q
  let s₀ := degreeSection ℬ d ⟨ψ q, ψ.map_mem q.property⟩
  have he₁ := pullbackGlobalSections_eq_pullbackSection i T s
  have he₂ := pullbackGlobalSections_eq_pullbackSection i₀ T₀ s₀
  change _ = pullbackGlobalSections i₀ T₀ s₀
  rw [he₁, he₂]
  exact squarePullbackIso_section h (pullbackTwistIso ψ hψ hS hg (d : ℤ)) s s₀
    (pullbackTwistIso_degreeSection ψ hψ hS hg d q)

end GradedReduction

section CoefficientReduction

variable {A k : Type} [CommRing A] [CommRing k]
    (red : A →+* k)
    {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of A)} {i₀ : X₀ ⟶ polynomialP3 (.of k)}
    {u : X₀ ⟶ X}

/-- Reduction of the twist on the embedded scheme agrees with the twist on its fibre. -/
@[no_expose]
def fibreTwistIso (hred : Function.Surjective red) (h : u ≫ i = i₀ ≫ modRed red) (d : ℕ) :
    (Scheme.Modules.pullback u).obj
        ((Scheme.Modules.pullback i).obj (twistingSheaf (grading A) (d : ℤ))) ≅
      (Scheme.Modules.pullback i₀).obj (twistingSheaf (grading k) (d : ℤ)) :=
  gradedSquareTwistIso (polyRed red) (irrelevant_le_map_polyGradedMap (Fin 4) red)
    (MvPolynomial.map_surjective red hred) (adjoin_degree_one A) h d

/-- Under the twist comparison, the pullback of a form agrees with the
restriction of its coefficient reduction. -/
theorem fibreTwistIso_evalForm (hred : Function.Surjective red)
    (h : u ≫ i = i₀ ≫ modRed red) {d : ℕ} (q : grading A d) :
    (fibreTwistIso red hred h d).hom.val.app (op ⊤)
        (pullbackSection u _ (evalForm i q)) =
      evalForm i₀ (GradedRingHom.gradedAddHom (polyRed red) d q) :=
  gradedSquareTwistIso_degreeSection (polyRed red) (irrelevant_le_map_polyGradedMap (Fin 4) red)
    (MvPolynomial.map_surjective red hred) (adjoin_degree_one A) h q

end CoefficientReduction

end HartshorneC
