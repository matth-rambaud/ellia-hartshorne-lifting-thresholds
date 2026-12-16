module

public import HartshorneC.Statement
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian

/-!
# Comparing the projective models

The statement uses projective space obtained by base change from polynomial
`Proj` over the integers. Stacks computes with polynomial `Proj` over the
coefficient ring itself. The coefficient base-change theorem identifies the
two models, compatibly with their structure morphisms and coefficient maps.

The coefficient rings are arbitrary objects of `CommRingCat` in the universe
used by `HartshorneC.P3`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal
open Stacks.ProjectiveCohomology

namespace HartshorneC

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The polynomial model on which Stacks defines its standard charts and
computes the cohomology of twisting sheaves. -/
abbrev polynomialP3 (R : CommRingCat) : Scheme :=
  Proj (polyGrading R 3)

/-- The two choices of structure morphism for the integral polynomial model
agree: their coefficient homomorphisms have source `ℤ`, hence are unique. -/
theorem universalStructure_eq_projModelToSpec :
    universalStructure = projModelToSpec ℤ 3 := by
  unfold universalStructure projModelToSpec
  apply congrArg (fun f : CommRingCat.of ℤ ⟶ CommRingCat.of (grading ℤ 0) =>
    Proj.toSpecZero (grading ℤ) ≫ Spec.map f)
  exact CommRingCat.hom_ext (Subsingleton.elim _ _)

/-- Polynomial projective space has the same defining Cartesian square as
the projective space used in the statement. -/
theorem polynomialP3_cartesian (R : CommRingCat) :
    IsPullback (projModelMap 3 (Int.castRingHom R)) (projModelToSpec R 3)
      universalStructure (fromIntegers R) := by
  rw [universalStructure_eq_projModelToSpec]
  exact (isPullback_projModelToSpec ℤ R 3 (Int.castRingHom R)).flip

/-- The projective space of the statement is canonically isomorphic to the
polynomial Proj model of Stacks. -/
def projectiveModelIso (R : CommRingCat) : P3 R ≅ polynomialP3 R :=
  (polynomialP3_cartesian R).isoPullback.symm

@[reassoc]
theorem projectiveModelIso_hom_structure (R : CommRingCat) :
    (projectiveModelIso R).hom ≫ projModelToSpec R 3 = structureMap R :=
  (polynomialP3_cartesian R).isoPullback_inv_snd

@[reassoc]
theorem projectiveModelIso_inv_structure (R : CommRingCat) :
    (projectiveModelIso R).inv ≫ structureMap R = projModelToSpec R 3 :=
  (polynomialP3_cartesian R).isoPullback_hom_snd

@[reassoc]
theorem projectiveModelIso_hom_integral (R : CommRingCat) :
    (projectiveModelIso R).hom ≫ projModelMap 3 (Int.castRingHom R) =
      pullback.fst universalStructure (fromIntegers R) :=
  (polynomialP3_cartesian R).isoPullback_inv_fst

@[reassoc]
theorem projectiveModelIso_inv_integral (R : CommRingCat) :
    (projectiveModelIso R).inv ≫ pullback.fst universalStructure (fromIntegers R) =
      projModelMap 3 (Int.castRingHom R) :=
  (polynomialP3_cartesian R).isoPullback_hom_fst

/-! The two elementary functoriality lemmas below avoid importing the separate
general comparison-naturality module. -/

private theorem projMap_congr {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (g₁ g₂ : 𝒜 →+*ᵍ ℬ) (h₁ : ℬ₊ ≤ 𝒜₊.map g₁) (h₂ : ℬ₊ ≤ 𝒜₊.map g₂)
    (h : g₁ = g₂) : Proj.map g₁ h₁ = Proj.map g₂ h₂ := by
  subst h
  rfl

/-- Functoriality of the polynomial model for coefficient maps. -/
theorem polynomialP3_map_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    projModelMap 3 g ≫ projModelMap 3 f = projModelMap 3 (g.comp f) := by
  have h : (polyGradedMap (Fin 4) g).comp (polyGradedMap (Fin 4) f) =
      polyGradedMap (Fin 4) (g.comp f) :=
    GradedRingHom.ext fun p => MvPolynomial.map_map f g p
  exact (Proj.map_comp (polyGradedMap (Fin 4) f)
    (polyGradedMap (Fin 4) g) _ _).symm.trans (projMap_congr _ _ _ _ h)

/-- The map to the integral polynomial model is natural in the coefficient ring. -/
theorem polynomialP3_map_integral {R S : CommRingCat} (f : R ⟶ S) :
    projModelMap 3 f.hom ≫ projModelMap 3 (Int.castRingHom R) =
      projModelMap 3 (Int.castRingHom S) := by
  rw [polynomialP3_map_comp]
  exact congrArg (projModelMap 3) (Subsingleton.elim _ _)

/-- The canonical model comparison carries the statement's coefficient map
to the coefficient map on polynomial Proj. -/
@[reassoc]
theorem projectiveModelIso_hom_naturality {R S : CommRingCat} (f : R ⟶ S) :
    ambientMap f ≫ (projectiveModelIso R).hom =
      (projectiveModelIso S).hom ≫ projModelMap 3 f.hom := by
  apply (polynomialP3_cartesian R).hom_ext
  · simp only [Category.assoc, projectiveModelIso_hom_integral,
      polynomialP3_map_integral]
    exact ambientMap_fst f
  · rw [Category.assoc, projectiveModelIso_hom_structure, ambientMap_structure,
      Category.assoc, projModelMap_comp_projModelToSpec,
      ← Category.assoc, projectiveModelIso_hom_structure]
    rfl

/-- The inverse comparison has the corresponding naturality square. -/
@[reassoc]
theorem projectiveModelIso_inv_naturality {R S : CommRingCat} (f : R ⟶ S) :
    projModelMap 3 f.hom ≫ (projectiveModelIso R).inv =
      (projectiveModelIso S).inv ≫ ambientMap f := by
  apply (cancel_epi (projectiveModelIso S).hom).mp
  rw [← Category.assoc, ← projectiveModelIso_hom_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end HartshorneC
