module

public import HartshorneC.PinchLineAlgebra
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveSpace.Cohomology
open Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection
open Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line in the polynomial model. -/
abbrev polynomialP1 (R : CommRingCat) : Scheme := AlgebraicGeometry.Proj (lineGrading R)

section GradedLineModel

variable {S B σ τ : Type} [CommRing S] [CommRing B]
    [SetLike σ S] [AddSubgroupClass σ S] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒮 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒮] [GradedRing ℬ]
    (ψ : 𝒮 →+*ᵍ ℬ)
    (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒮).map ψ)
    (hS : Function.Surjective (ψ : S → B))
    (hg : Algebra.adjoin (𝒮 0) (𝒮 1 : Set S) = ⊤)

private theorem projMap_twistIso_pullbackGlobalSections (d : ℕ) (q : 𝒮 d) :
    (pullbackTwistIso ψ hψ hS hg (d : ℤ)).hom.val.app (op ⊤)
        (pullbackGlobalSections (AlgebraicGeometry.Proj.map ψ hψ)
          (twistingSheaf 𝒮 (d : ℤ)) (degreeSection 𝒮 d q)) =
      degreeSection ℬ d (GradedRingHom.gradedAddHom ψ d q) := by
  let f := AlgebraicGeometry.Proj.map ψ hψ
  let T := twistingSheaf 𝒮 (d : ℤ)
  let s := degreeSection 𝒮 d q
  have he : pullbackGlobalSections f T s = pullbackSection f T s :=
    SectionsEqualizer.pullbackGlobalSections_unit f T s
  change (pullbackTwistIso ψ hψ hS hg (d : ℤ)).hom.val.app (op ⊤)
    (pullbackGlobalSections f T s) = _
  rw [he]
  exact pullbackTwistIso_degreeSection ψ hψ hS hg d q

include hS hg

private theorem projMap_forms_surjective (d : ℕ)
    (htarget : Function.Surjective (degreeSection ℬ d)) :
    Function.Surjective (fun q : 𝒮 d => pullbackGlobalSections (AlgebraicGeometry.Proj.map ψ hψ)
      (twistingSheaf 𝒮 (d : ℤ)) (degreeSection 𝒮 d q)) := by
  let E : (AlgebraicGeometry.Proj ℬ).Modules ⥤
      ModuleCat ((AlgebraicGeometry.Proj ℬ).ringCatSheaf.obj.obj (op ⊤)) :=
    SheafOfModules.evaluation _ (op ⊤)
  let e := pullbackTwistIso ψ hψ hS hg (d : ℤ)
  have hinj : Function.Injective (E.map e.hom) :=
    (ConcreteCategory.bijective_of_isIso (E.mapIso e).hom).injective
  intro s
  obtain ⟨q₀, hq₀⟩ := htarget (E.map e.hom s)
  obtain ⟨q, hq⟩ := Proj.gradedAddHom_surjective_of_surjective ψ hS d q₀
  refine ⟨q, hinj ?_⟩
  have h := projMap_twistIso_pullbackGlobalSections ψ hψ hS hg d q
  exact h.trans ((congrArg (degreeSection ℬ d) hq).trans hq₀)

private theorem projMap_pullbackGlobalSections_eq_zero_of_map_eq_zero
    {d : ℕ} (q : 𝒮 d) (hq : ψ (q : S) = 0) :
    pullbackGlobalSections (AlgebraicGeometry.Proj.map ψ hψ)
      (twistingSheaf 𝒮 (d : ℤ)) (degreeSection 𝒮 d q) = 0 := by
  let E : (AlgebraicGeometry.Proj ℬ).Modules ⥤
      ModuleCat ((AlgebraicGeometry.Proj ℬ).ringCatSheaf.obj.obj (op ⊤)) :=
    SheafOfModules.evaluation _ (op ⊤)
  let e := pullbackTwistIso ψ hψ hS hg (d : ℤ)
  have hinj : Function.Injective (E.map e.hom) :=
    (ConcreteCategory.bijective_of_isIso (E.mapIso e).hom).injective
  have hred : GradedRingHom.gradedAddHom ψ d q = 0 := Subtype.ext hq
  have h := projMap_twistIso_pullbackGlobalSections ψ hψ hS hg d q
  change E.map e.hom (pullbackGlobalSections (AlgebraicGeometry.Proj.map ψ hψ)
    (twistingSheaf 𝒮 (d : ℤ)) (degreeSection 𝒮 d q)) = _ at h
  apply hinj
  rw [h, hred, degreeSection_zero]
  exact (E.map e.hom).hom.map_zero.symm

end GradedLineModel

namespace LineFrame.UnitMinor

variable {R : Type} [CommRing R] {L : LineFrame R}

/-- The projective line embedded by its parametrizing frame. -/
def embedding (P : LineFrame.UnitMinor L) :
    AlgebraicGeometry.Proj (lineGrading R) ⟶ AlgebraicGeometry.Proj (grading R) :=
  AlgebraicGeometry.Proj.map L.lineGradedMap
    (Proj.irrelevant_le_map_of_surjective L.lineGradedMap P.lineGradedMap_surjective)

instance embedding_isClosedImmersion (P : LineFrame.UnitMinor L) :
    IsClosedImmersion P.embedding :=
  Proj.isClosedImmersion_map_of_surjective' L.lineGradedMap P.lineGradedMap_surjective

/-- Every section of the restricted ambient twist on the embedded line is the
restriction of a homogeneous form of the same degree. -/
theorem evalForm_surjective (P : LineFrame.UnitMinor L) (d : ℕ) :
    Function.Surjective (fun q : grading R d => evalForm P.embedding q) :=
  projMap_forms_surjective L.lineGradedMap
    (Proj.irrelevant_le_map_of_surjective L.lineGradedMap P.lineGradedMap_surjective)
    P.lineGradedMap_surjective (adjoin_degree_one R) d (exists_degreeSection_eq_of_commRing R 1 d)

/-- Restriction of global sections to the embedded line is surjective in
every nonnegative degree, in particular in degree one. -/
theorem restriction_surjective (P : LineFrame.UnitMinor L) (d : ℕ) :
    Function.Surjective (pullbackGlobalSections P.embedding (twistingSheaf (grading R) (d : ℤ))) :=
  (restriction_surjective_iff_polynomial P.embedding d).mpr (P.evalForm_surjective d)

/-- A form killed by substitution belongs to the projective ideal of the line. -/
theorem mem_projectiveIdeal_of_lineGradedMap_eq_zero (P : LineFrame.UnitMinor L)
    {d : ℕ} (q : grading R d) (hq : L.lineGradedMap (q : Poly R) = 0) :
    (q : Poly R) ∈ idealOfClosedSubscheme (grading R) P.embedding :=
  (mem_projectiveIdeal_iff_restriction_eq_zero P.embedding q).mpr
    (projMap_pullbackGlobalSections_eq_zero_of_map_eq_zero L.lineGradedMap
      (Proj.irrelevant_le_map_of_surjective L.lineGradedMap P.lineGradedMap_surjective)
      P.lineGradedMap_surjective (adjoin_degree_one R) q hq)

/-- Each nonpivot equation is in the projective ideal of the embedded line. -/
theorem equation_mem_projectiveIdeal (P : LineFrame.UnitMinor L) (ℓ : Fin 4) :
    (P.equation ℓ : Poly R) ∈ idealOfClosedSubscheme (grading R) P.embedding :=
  P.mem_projectiveIdeal_of_lineGradedMap_eq_zero (P.equation ℓ) (P.lineGradedMap_equation ℓ)

end LineFrame.UnitMinor
end HartshorneC
