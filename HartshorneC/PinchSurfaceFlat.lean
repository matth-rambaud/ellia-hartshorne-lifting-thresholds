module

public import HartshorneC.PinchSurfaceAlgebra
public import HartshorneC.PinchSurfaceGeometry
public import HartshorneC.PinchLineChart
public import HartshorneC.PinchLineIntersectionCharts

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Each standard affine chart of the hypersurface is flat over the base
when the polynomial on that chart defines a flat quotient. -/
private theorem flat_projectiveHypersurface_chart {A : Type} [CommRing A] {d : ℕ}
    (q : grading A d) (j : Fin 4)
    (hflat : Module.Flat A (MvPolynomial (Fin 3) A ⧸ Ideal.span {dehomCoeff A j (q : Poly A)})) :
    Flat ((hypersurfaceIdeal q).subschemeCover.f (projectiveCoordinateChart A j) ≫
      projectiveHypersurfaceι q ≫ projModelToSpec A 3) := by
  let I := hypersurfaceIdeal q
  let U := projectiveCoordinateChart A j
  let p := projModelToSpec A 3
  let := sectionsAlgebra p U.val
  let B := Γ(AlgebraicGeometry.Proj (grading A), U.val)
  let e : MvPolynomial (Fin 3) A ≃ₐ[A] B :=
    AlgEquiv.ofCommutes (sectionsChartEquiv A j) (fun a => coordinateOpen_coeff j a)
  have he : I.ideal U = (Ideal.span {dehomCoeff A j (q : Poly A)}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    exact hypersurfaceIdeal_chart q j
  let e' := Ideal.quotientEquivAlg (R₁ := A) _ _ e he
  have : Module.Flat A (B ⧸ I.ideal U) := Module.Flat.of_linearEquiv e'.symm.toLinearEquiv
  have hSpec : Flat (Spec.map (CommRingCat.ofHom (algebraMap A (B ⧸ I.ideal U)))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))
  have hp := affineOpen_fromSpec_comp_structure p U
  have hi : I.subschemeCover.f U ≫ I.subschemeι = g ≫ U.property.fromSpec :=
    (I.subschemeCover_map_subschemeι U).trans (Category.assoc g U.property.isoSpec.inv U.val.ι)
  have hchart : I.subschemeCover.f U ≫ I.subschemeι ≫ p =
      g ≫ (U.property.fromSpec ≫ p) :=
    (Category.assoc (I.subschemeCover.f U) I.subschemeι p).symm.trans
      ((congrArg (fun k : Spec (.of (B ⧸ I.ideal U)) ⟶ AlgebraicGeometry.Proj (grading A) =>
        k ≫ p) hi).trans (Category.assoc g U.property.fromSpec p))
  have hfinish : g ≫ (U.property.fromSpec ≫ p) =
      Spec.map (CommRingCat.ofHom (algebraMap A (B ⧸ I.ideal U))) :=
    (congrArg (g ≫ ·) hp).trans (Spec.map_comp _ _).symm
  exact (hchart.trans hfinish).symm ▸ hSpec

/-- A projective hypersurface over a principal truncation of a DVR is flat
when its homogeneous equation has nonzero reduction. This uses all four
standard affine charts, without imposing a monic-coordinate condition. -/
theorem flat_projectiveHypersurface_of_nonzero_reduction
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {red : R →+* K}
    (hred : Function.Surjective red) (hredπ : red π = 0)
    {d : ℕ} (q : grading (Trunc π n) d)
    (hq : MvPolynomial.map (truncRed red hredπ hn) (q : Poly (Trunc π n)) ≠ 0) :
    Flat (projectiveHypersurfaceι q ≫ projModelToSpec (Trunc π n) 3) := by
  classical
  let A := Trunc π n
  let I := hypersurfaceIdeal q
  let U (j : Fin 4) := projectiveCoordinateChart A j
  let cover : I.subscheme.OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 4) (fun j => I.subschemeCover.openCover.X (U j))
      (fun j => I.subschemeCover.openCover.f (U j)) (fun x => by
        have hx : I.subschemeι x ∈ ⨆ j : Fin 4, (U j).val := by
          change I.subschemeι x ∈ ⨆ j : Fin 4, Proj.basicOpen (grading A) (MvPolynomial.X j)
          rw [Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top A 3]
          trivial
        obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        have : IsOpenImmersion (I.subschemeCover.f (U j)) := I.subschemeCover.map_prop (U j)
        have hr : x ∈ (I.subschemeCover.f (U j)).opensRange := by
          rw [I.opensRange_subschemeCover_map]
          exact hj
        obtain ⟨y, hy⟩ := hr
        exact ⟨j, y, hy⟩) (fun j => I.subschemeCover.map_prop (U j))
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  refine IsZariskiLocalAtSource.of_openCover (P := @Flat) cover fun j => ?_
  change Fin 4 at j
  change Flat (I.subschemeCover.f (U j) ≫ projectiveHypersurfaceι q ≫ projModelToSpec A 3)
  apply flat_projectiveHypersurface_chart q j
  apply flat_trunc_polynomial_quotient hπ hn hred hredπ
  rw [dehomCoeff_map]
  exact dehomCoeff_ne_zero_of_homogeneous
    (GradedRingHom.gradedAddHom (polyRed (truncRed red hredπ hn)) d q) hq j

#print axioms flat_projectiveHypersurface_of_nonzero_reduction

end HartshorneC
