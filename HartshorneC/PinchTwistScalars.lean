module

public import HartshorneC.PinchTwistReduction
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.StructureMorphism
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem projModelToSpec_appTop_val {R : Type} [CommRing R] (a : R)
    (x : ProjectiveSpectrum.top (grading R)) :
    HomogeneousLocalization.val
        (((projModelToSpec R 3).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)).val ⟨x, trivial⟩) =
      algebraMap (Poly R) (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
        (MvPolynomial.C a) := by
  let f := polyDegreeZeroHom R 3
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (projModelToSpec R 3).appTop =
      f ≫ (Scheme.ΓSpecIso (CommRingCat.of (grading R 0))).inv ≫
        (Proj.toSpecZero (grading R)).appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, projModelToSpec_eq]
    simp only [Scheme.Hom.appTop, Scheme.Hom.comp_app, Scheme.Hom.preimage_top]
    rfl
  have ha := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h) a
  change (projModelToSpec R 3).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) =
    (Proj.toSpecZero (grading R)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (grading R 0))).inv (f a)) at ha
  rw [ha]
  exact Stacks.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val (grading R) (f a) x

private theorem degreeSection_coeff_smul {R : Type} [CommRing R] {d : ℕ}
    (a : R) (q : grading R d) :
    let T : (polynomialP3 (.of R)).Modules := twistingSheaf (grading R) (d : ℤ)
    let a' : Γ(polynomialP3 (.of R), ⊤) :=
      (projModelToSpec R 3).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)
    a' • (show Γ(T, ⊤) from degreeSection (grading R) d q) =
      (show Γ(T, ⊤) from degreeSection (grading R) d (a • q)) := by
  dsimp only
  refine Subtype.ext (funext fun x => ?_)
  change HomogeneousLocalization.val (((projModelToSpec R 3).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)).val x) •
      LocalizedModule.mk (q : Poly R) (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl) =
    LocalizedModule.mk ((a • q : grading R d) : Poly R)
      (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl)
  have hval : HomogeneousLocalization.val (((projModelToSpec R 3).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)).val x) =
      Localization.mk (MvPolynomial.C a) (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl) :=
    (projModelToSpec_appTop_val a x.val).trans
      (Localization.mk_one_eq_algebraMap (MvPolynomial.C a)).symm
  rw [hval, LocalizedModule.mk_smul_mk, one_mul, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul, smul_eq_mul]

/-- Restricting a form commutes with scalar multiplication through the
structure morphism of the embedded scheme. -/
theorem evalForm_smul {R : Type} [CommRing R] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of R)) {d : ℕ} (a : R) (q : grading R d) :
    evalForm i (a • q) =
      (i ≫ projModelToSpec R 3).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) •
        evalForm i q := by
  let T : (polynomialP3 (.of R)).Modules := twistingSheaf (grading R) (d : ℤ)
  let c : Γ(polynomialP3 (.of R), ⊤) :=
    (projModelToSpec R 3).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)
  let z : Γ(T, ⊤) := degreeSection (grading R) d q
  have hdeg : c • z = (show Γ(T, ⊤) from degreeSection (grading R) d (a • q)) :=
    degreeSection_coeff_smul a q
  have hc : i.appTop c =
      (i ≫ projModelToSpec R 3).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) :=
    congrArg (fun f : Γ(Spec (.of R), ⊤) ⟶ Γ(X, ⊤) =>
      f ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)) (Scheme.Hom.comp_appTop i _).symm
  exact (congrArg (fun s : Γ(T, ⊤) => pullbackGlobalSections i T s) hdeg.symm).trans
    ((SectionsEqualizer.pullbackGlobalSections_smul i T c z).trans
      (congrArg (fun r : Γ(X, ⊤) => r • evalForm i q) hc))

/-- Coefficient reduction on any homogeneous piece is semilinear over the
coefficient homomorphism. -/
theorem homogeneous_reduce_smul {A k : Type} [CommRing A] [CommRing k]
    (red : A →+* k) {d : ℕ} (a : A) (q : grading A d) :
    GradedRingHom.gradedAddHom (polyRed red) d (a • q) =
      red a • GradedRingHom.gradedAddHom (polyRed red) d q := by
  apply Subtype.ext
  change MvPolynomial.map red (a • (q : Poly A)) =
    red a • (MvPolynomial.map red (q : Poly A) : Poly k)
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]

end HartshorneC
