module

public import HartshorneC.PinchSurfaceGeometry
public import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open HomogeneousLocalization
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem appLE_chartFraction_of_gradMap
    {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ)
    {f : A} {g : B} (hfg : ψ f = g) {d : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ ℬ d)
    (hle : Proj.basicOpen ℬ g ≤ (AlgebraicGeometry.Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen 𝒜 f)
    (n : ℕ) (q : 𝒜 (n • d)) :
    ((AlgebraicGeometry.Proj.map ψ hψ).appLE (Proj.basicOpen 𝒜 f) (Proj.basicOpen ℬ g) hle).hom
        (chartFraction 𝒜 hf n q) =
      chartFraction ℬ hg n ⟨ψ q, ψ.map_mem q.property⟩ := by
  subst g
  have he := Proj.awayToSection_comp_appLE ψ hψ hf
  have h := congrArg (fun k : CommRingCat.of (Away 𝒜 f) ⟶ Γ(AlgebraicGeometry.Proj ℬ, Proj.basicOpen ℬ (ψ f)) =>
    k (Away.mk 𝒜 hf n (q : A) q.property)) he
  change _ = (Proj.awayToSection ℬ (ψ f)).hom ((Away.map ψ f) (Away.mk 𝒜 hf n (q : A) q.property)) at h
  rw [Away.map_mk] at h
  exact h

private theorem projectiveCoordinateChart_le_preimage {A K : Type} [CommRing A] [CommRing K]
    (red : A →+* K) (j : Fin 4) :
    (projectiveCoordinateChart K j).val ≤ (modRed red) ⁻¹ᵁ (projectiveCoordinateChart A j).val := by
  change Proj.basicOpen (grading K) (MvPolynomial.X j) ≤
    AlgebraicGeometry.Proj.map (polyRed red) (irrelevant_le_map_polyGradedMap (Fin 4) red) ⁻¹ᵁ
      Proj.basicOpen (grading A) (MvPolynomial.X j)
  rw [Proj.map_preimage_basicOpen]
  exact le_of_eq (congrArg (Proj.basicOpen (grading K)) (MvPolynomial.map_X red j)).symm

private theorem projectiveHypersurface_chart_generator_baseChange
    {A K : Type} [CommRing A] [CommRing K] (red : A →+* K)
    {d : ℕ} (q : grading A d) (j : Fin 4) :
    let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
    ((modRed red).appLE (projectiveCoordinateChart A j).val (projectiveCoordinateChart K j).val
        (projectiveCoordinateChart_le_preimage red j)).hom
        (sectionsChartEquiv A j (dehomCoeff A j (q : Poly A))) =
      sectionsChartEquiv K j (dehomCoeff K j (q₀ : Poly K)) := by
  let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
  let b : grading A (d • 1) := ⟨q, by simp⟩
  let b₀ : grading K (d • 1) := ⟨q₀, by simp⟩
  have hA := sectionsChartEquiv_dehomCoeff A j d (q : Poly A) b.property
  have hK := sectionsChartEquiv_dehomCoeff K j d (q₀ : Poly K) b₀.property
  have he := appLE_chartFraction_of_gradMap (polyRed red)
    (irrelevant_le_map_polyGradedMap (Fin 4) red)
    (MvPolynomial.map_X red j) (X_mem_degree_one A j) (X_mem_degree_one K j)
    (projectiveCoordinateChart_le_preimage red j) d b
  exact (congrArg (fun z => ((modRed red).appLE
      (projectiveCoordinateChart A j).val (projectiveCoordinateChart K j).val
      (projectiveCoordinateChart_le_preimage red j)).hom z) hA).trans (he.trans hK.symm)

/-- The pullback of a hypersurface ideal along any coefficient map is the
hypersurface ideal of the coefficientwise image of the form. -/
theorem projectiveHypersurface_ideal_baseChange {A K : Type} [CommRing A] [CommRing K]
    (red : A →+* K) {d : ℕ} (q : grading A d) :
    (hypersurfaceIdeal q).comap (modRed red) =
      hypersurfaceIdeal (GradedRingHom.gradedAddHom (polyRed red) d q) := by
  let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
  let U := projectiveCoordinateChart K
  have hcov : ⨆ j : Fin 4, (U j).val = ⊤ :=
    Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top K 3
  have h (j : Fin 4) :
      ((hypersurfaceIdeal q).comap (modRed red)).ideal (U j) = (hypersurfaceIdeal q₀).ideal (U j) := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE (hypersurfaceIdeal q) (modRed red)
        (projectiveCoordinateChart A j) (U j) (projectiveCoordinateChart_le_preimage red j)]
    change ((hypersurfaceIdeal q).ideal (projectiveCoordinateChart A j)).map _ =
      (hypersurfaceIdeal q₀).ideal (projectiveCoordinateChart K j)
    rw [hypersurfaceIdeal_chart, hypersurfaceIdeal_chart, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun y => Ideal.span {y}) (projectiveHypersurface_chart_generator_baseChange red q j)
  exact le_antisymm (Scheme.IdealSheafData.le_of_iSup_eq_top U hcov (fun j => (h j).le))
    (Scheme.IdealSheafData.le_of_iSup_eq_top U hcov (fun j => (h j).ge))

/-- The projective hypersurface commutes with arbitrary coefficient change,
including with field extensions. -/
theorem projectiveHypersurface_pullback {A K : Type} [CommRing A] [CommRing K]
    (red : A →+* K) {d : ℕ} (q : grading A d) :
    let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
    ∃ g : projectiveHypersurface q₀ ⟶ projectiveHypersurface q,
      IsPullback (projectiveHypersurfaceι q₀) g (modRed red) (projectiveHypersurfaceι q) := by
  let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
  let I := hypersurfaceIdeal q
  let J := hypersurfaceIdeal q₀
  let r := modRed red
  have h : J = I.comap r := (projectiveHypersurface_ideal_baseChange red q).symm
  let e : J.subscheme ≅ pullback r I.subschemeι :=
    eqToIso (congrArg Scheme.IdealSheafData.subscheme h) ≪≫ I.comapIso r
  have hfst : e.hom ≫ pullback.fst r I.subschemeι = J.subschemeι := by
    change (eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫
      (I.comapIso r).hom) ≫ pullback.fst r I.subschemeι = _
    rw [Category.assoc, I.comapIso_hom_fst]
    have hcast (D D' : (polynomialP3 (.of K)).IdealSheafData) (hh : D = D') :
        eqToHom (congrArg Scheme.IdealSheafData.subscheme hh) ≫ D'.subschemeι =
          D.subschemeι := by
      subst D'
      simp
    exact hcast J (I.comap r) h
  refine ⟨e.hom ≫ pullback.snd r I.subschemeι, IsPullback.of_iso_pullback ⟨?_⟩ e hfst rfl⟩
  change J.subschemeι ≫ r = (e.hom ≫ pullback.snd r I.subschemeι) ≫ I.subschemeι
  rw [← hfst, Category.assoc, pullback.condition, ← Category.assoc]

/-- The Cartesian base change of a projective hypersurface over the
coefficient spectrum is the hypersurface of the new form. -/
theorem projectiveHypersurface_baseChange {A K : Type} [CommRing A] [CommRing K]
    (red : A →+* K) {d : ℕ} (q : grading A d) :
    let q₀ := GradedRingHom.gradedAddHom (polyRed red) d q
    ∃ g : projectiveHypersurface q₀ ⟶ projectiveHypersurface q,
      IsPullback g (projectiveHypersurfaceι q₀ ≫ projModelToSpec K 3)
        (projectiveHypersurfaceι q ≫ projModelToSpec A 3) (Spec.map (CommRingCat.ofHom red)) := by
  obtain ⟨g, h⟩ := projectiveHypersurface_pullback red q
  exact ⟨g, h.flip.paste_vert (isPullback_projModelToSpec A K 3 red).flip⟩

#print axioms projectiveHypersurface_baseChange

end HartshorneC
