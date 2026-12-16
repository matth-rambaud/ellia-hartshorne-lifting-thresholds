module

public import HartshorneC.IncidenceBertiniJacobian
public import HartshorneC.PinchSurfaceFlat
public import HartshorneC.PinchLineProjective
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmooth

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k]

/-- The chart presentation uses three variables and one equation, matched
to the variable with invertible partial derivative. -/
def chartHypersurfacePresentation (G : MvPolynomial (Fin 3) k) (i : Fin 3) :
    Algebra.PreSubmersivePresentation k (MvPolynomial (Fin 3) k ⧸ Ideal.span {G}) (Fin 3) (Fin 1) :=
  (Algebra.PreSubmersivePresentation.naive (v := fun _ : Fin 1 => G) (fun _ => i)
    (Function.injective_of_subsingleton _)).ofAlgEquiv
    (Ideal.quotientEquivAlgOfEq k (by rw [Set.range_const]))

theorem chartHypersurfacePresentation_jacobian (G : MvPolynomial (Fin 3) k) (i : Fin 3) :
    (chartHypersurfacePresentation G i).jacobian = Ideal.Quotient.mk _ (pderiv i G) := by
  rw [chartHypersurfacePresentation, Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv,
    Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
  rfl

/-- Localizing at the partial derivative gives a submersive presentation. -/
def chartHypersurfaceAwayPresentation (G : MvPolynomial (Fin 3) k) (i : Fin 3)
    (T : Type) [CommRing T] [Algebra (MvPolynomial (Fin 3) k ⧸ Ideal.span {G}) T]
    [Algebra k T] [IsScalarTower k (MvPolynomial (Fin 3) k ⧸ Ideal.span {G}) T]
    [IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {G}) (pderiv i G)) T] :
    Algebra.SubmersivePresentation k T (Unit ⊕ Fin 3) (Unit ⊕ Fin 1) where
  __ := (Algebra.PreSubmersivePresentation.localizationAway T
    (Ideal.Quotient.mk (Ideal.span {G}) (pderiv i G))).comp (chartHypersurfacePresentation G i)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian,
      chartHypersurfacePresentation_jacobian, Algebra.smul_def]
    have h := IsLocalization.Away.algebraMap_isUnit (S := T)
      (Ideal.Quotient.mk (Ideal.span {G}) (pderiv i G))
    exact h.mul h

theorem locally_isStandardSmoothOfRelativeDimension_chartHypersurface {G : MvPolynomial (Fin 3) k}
    (h : Ideal.span (Set.range fun i : Fin 3 => Ideal.Quotient.mk (Ideal.span {G}) (pderiv i G)) = ⊤) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)
      (algebraMap k (MvPolynomial (Fin 3) k ⧸ Ideal.span {G})) := by
  refine ⟨_, h, fun t ht => ?_⟩
  obtain ⟨i, rfl⟩ := ht
  rw [← IsScalarTower.algebraMap_eq]
  apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 2)).mpr
  exact (chartHypersurfaceAwayPresentation G i _).isStandardSmoothOfRelativeDimension (by
    simp [Algebra.Presentation.dimension])

/-- On each affine chart, the quotient by the dehomogenized equation is
locally standard smooth of relative dimension two. -/
private theorem smooth_projectiveHypersurface_chart {d : ℕ}
    (q : grading k d) (j : Fin 4)
    (hJac : Ideal.span (insert (dehomCoeff k j (q : Poly k))
      (Set.range fun i : Fin 3 => pderiv i (dehomCoeff k j (q : Poly k)))) = ⊤) :
    SmoothOfRelativeDimension 2
      ((hypersurfaceIdeal q).subschemeCover.f (projectiveCoordinateChart k j) ≫
        projectiveHypersurfaceι q ≫ projModelToSpec k 3) := by
  let I := hypersurfaceIdeal q
  let U := projectiveCoordinateChart k j
  let p := projModelToSpec k 3
  let := sectionsAlgebra p U.val
  let B := Γ(AlgebraicGeometry.Proj (grading k), U.val)
  let G := dehomCoeff k j (q : Poly k)
  let e : MvPolynomial (Fin 3) k ≃ₐ[k] B :=
    AlgEquiv.ofCommutes (sectionsChartEquiv k j) (fun a => coordinateOpen_coeff j a)
  have he : I.ideal U = (Ideal.span {G}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    exact hypersurfaceIdeal_chart q j
  let e' := Ideal.quotientEquivAlg (R₁ := k) _ _ e he
  have hLocal : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)
      (algebraMap k (MvPolynomial (Fin 3) k ⧸ Ideal.span {G})) :=
    locally_isStandardSmoothOfRelativeDimension_chartHypersurface
      (quotient_derivatives_span_eq_top hJac)
  have hSpec : SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap k (B ⧸ I.ideal U)))) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)).mpr
    have hcomp : algebraMap k (B ⧸ I.ideal U) = e'.toRingHom.comp
        (algebraMap k (MvPolynomial (Fin 3) k ⧸ Ideal.span {G})) :=
      RingHom.ext fun a => (e'.commutes a).symm
    rw [hcomp]
    exact (RingHom.locally_respectsIso
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso).1 _ _ hLocal
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))
  have hp := affineOpen_fromSpec_comp_structure p U
  have hi : I.subschemeCover.f U ≫ I.subschemeι = g ≫ U.property.fromSpec :=
    (I.subschemeCover_map_subschemeι U).trans (Category.assoc g U.property.isoSpec.inv U.val.ι)
  have hchart : I.subschemeCover.f U ≫ I.subschemeι ≫ p =
      g ≫ (U.property.fromSpec ≫ p) :=
    (Category.assoc (I.subschemeCover.f U) I.subschemeι p).symm.trans
      ((congrArg (fun l : Spec (.of (B ⧸ I.ideal U)) ⟶ AlgebraicGeometry.Proj (grading k) =>
        l ≫ p) hi).trans (Category.assoc g U.property.fromSpec p))
  have hfinish : g ≫ (U.property.fromSpec ≫ p) =
      Spec.map (CommRingCat.ofHom (algebraMap k (B ⧸ I.ideal U))) :=
    (congrArg (g ≫ ·) hp).trans (Spec.map_comp _ _).symm
  exact (hchart.trans hfinish).symm ▸ hSpec

/-- The projective hypersurface from the ideal-sheaf construction is smooth
of relative dimension two if its homogeneous gradient has no geometric
singularity. -/
theorem smoothOfRelativeDimension_projectiveHypersurface_of_gradient {d : ℕ}
    (q : grading k d)
    (hJac : ∀ (T : Type) [Field T] (f : k →+* T) (v : Fin 4 → T), v ≠ 0 →
      ¬ vanishingGradient (MvPolynomial.map f (q : Poly k)) v) :
    SmoothOfRelativeDimension 2 (projectiveHypersurfaceι q ≫ projModelToSpec k 3) := by
  classical
  let I := hypersurfaceIdeal q
  let U (j : Fin 4) := projectiveCoordinateChart k j
  let cover : I.subscheme.OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 4) (fun j => I.subschemeCover.openCover.X (U j))
      (fun j => I.subschemeCover.openCover.f (U j)) (fun x => by
        have hx : I.subschemeι x ∈ ⨆ j : Fin 4, (U j).val := by
          change I.subschemeι x ∈ ⨆ j : Fin 4, Proj.basicOpen (grading k) (MvPolynomial.X j)
          rw [Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 3]
          trivial
        obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        have : IsOpenImmersion (I.subschemeCover.f (U j)) := I.subschemeCover.map_prop (U j)
        have hr : x ∈ (I.subschemeCover.f (U j)).opensRange := by
          rw [I.opensRange_subschemeCover_map]
          exact hj
        obtain ⟨y, hy⟩ := hr
        exact ⟨j, y, hy⟩) (fun j => I.subschemeCover.map_prop (U j))
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 2)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2))
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension 2) cover fun j => ?_
  change Fin 4 at j
  change SmoothOfRelativeDimension 2
    (I.subschemeCover.f (U j) ≫ projectiveHypersurfaceι q ≫ projModelToSpec k 3)
  exact smooth_projectiveHypersurface_chart q j (dehomogenized_jacobian_ideal_eq_top q.property hJac j)

namespace Configuration

variable {p : ℕ} {ι : ZMod p →+* k} [Infinite k] [Fintype (ZMod p)]

/-- A containing projective hypersurface smooth of relative dimension two,
over the algebraic closure of a purely transcendental extension of the
configuration field. -/
theorem exists_smooth_projectiveHypersurface (D : Configuration ι) (d : ℕ)
    (hd : Fintype.card (LineLabel p) ≤ d) :
    ∃ (m : ℕ) (q : grading (GenericCoefficientField k (Fin m)) (d + 1)),
      (q : Poly (GenericCoefficientField k (Fin m))) ≠ 0 ∧
      SmoothOfRelativeDimension 2 (projectiveHypersurfaceι q ≫
        projModelToSpec (GenericCoefficientField k (Fin m)) 3) ∧
      ∀ a (P : (D.lineOver (K := GenericCoefficientField k (Fin m)) a).UnitMinor),
        ∃ j : polynomialP1 (.of (GenericCoefficientField k (Fin m))) ⟶ projectiveHypersurface q,
          j ≫ projectiveHypersurfaceι q = P.embedding := by
  obtain ⟨m, F, hF0, hF, hLines, hJac⟩ := D.exists_gradient_nonsingular_containing_form d hd
  let q : grading (GenericCoefficientField k (Fin m)) (d + 1) := ⟨F, hF⟩
  refine ⟨m, q, hF0, smoothOfRelativeDimension_projectiveHypersurface_of_gradient q hJac, ?_⟩
  intro a P
  exact exists_factor_through_projectiveHypersurface q P.embedding
    (P.mem_projectiveIdeal_of_lineGradedMap_eq_zero q (hLines a))

end Configuration
end HartshorneC
