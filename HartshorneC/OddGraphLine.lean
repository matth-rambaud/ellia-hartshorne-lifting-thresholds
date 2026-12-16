module

public import HartshorneC.OddFrobeniusGraph
public import HartshorneC.OddGraphFibreLegendre
public import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.Basic

/-!
# The relative Frobenius graph line bundle

The zero divisor of the graph-pointed Legendre family has integral
fibres in its ambient family. A flat ideal lift of the graph produces
a flat embedded lift of the graph itself.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ModuliEllipticCurves
open HartshorneC.IncidenceLegendre Stacks.Divisors

namespace HartshorneC.OddGraph

universe u

/-- Each residue-field fibre of a pointed elliptic family is integral. -/
theorem isIntegral_fibre_of_isElliptic {S : Scheme.{u}} (E : PointedFamily S)
    (hE : E.IsElliptic) (t : S) : IsIntegral (E.map.fiber t) := by
  let a := S.fromSpecResidueField t
  let F := E.pullback a
  let h := IsPullback.of_hasPullback E.map a
  have hProper : IsProper F.map := MorphismProperty.IsStableUnderBaseChange.of_isPullback h hE.1
  have hSmooth : SmoothOfRelativeDimension 1 F.map :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback h hE.2.1
  exact @GenusOne.isIntegral (S.residueField t) inferInstance F.total F.map hProper hSmooth
    (hE.2.2 t).1

/-- If the pulled-back ideal is the kernel of a closed immersion, that
closed immersion presents the pulled-back closed subscheme. -/
theorem exists_isPullback_of_comap_eq_ker {X X₀ Z₀ : Scheme.{u}} {r : X₀ ⟶ X}
    (γ : Z₀ ⟶ X₀) [IsClosedImmersion γ] (D : X.IdealSheafData) (hD : D.comap r = γ.ker) :
    ∃ j : Z₀ ⟶ D.subscheme, IsPullback j γ D.subschemeι r := by
  have h₀ : ∃ j₀ : (D.comap r).subscheme ⟶ D.subscheme,
      IsPullback j₀ (D.comap r).subschemeι D.subschemeι r := by
    let j₀ := (D.comapIso r).hom ≫ pullback.snd r D.subschemeι
    refine ⟨j₀, ?_⟩
    refine ((IsPullback.of_hasPullback r D.subschemeι).of_iso' (D.comapIso r)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_).flip
    · simp
    · simp [j₀]
    · simp
    · simp
  rw [hD] at h₀
  obtain ⟨j₀, hj₀⟩ := h₀
  refine ⟨γ.toImage ≫ j₀, hj₀.of_iso' (asIso γ.toImage) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp
  · exact (Category.comp_id γ).symm ▸
      (Scheme.Hom.toImage_imageι γ)
  · simp
  · simp

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- The invertible module of the relative Frobenius graph. -/
abbrev legendreFrobeniusGraphLineBundle (param : k) :
    (product param (frobenius k p param)).Modules :=
  divisorSheaf (relativeFrobeniusGraph p k param).ker

theorem isInvertible_legendreFrobeniusGraphLineBundle (hp₂ : p ≠ 2) (param : k)
    (h₀ : param ≠ 0) (h₁ : param ≠ 1) :
    SheafOfModules.IsInvertible _ _ (legendreFrobeniusGraphLineBundle p k param) := by
  let : IsEffectiveCartierDivisor (relativeFrobeniusGraph p k param).ker :=
    (isRelativeEffectiveCartierDivisor_legendreFrobeniusGraph p k hp₂ param h₀ h₁).1
  exact isInvertible_divisorSheaf _

/-- The specialization of the Witt model of the first factor is surjective
on points. -/
theorem surjective_mapFamily_wittReduction [PerfectRing k p] (θ : W₂) :
    Function.Surjective (mapFamily red θ) := by
  let : Subsingleton (Spec (CommRingCat.of W₂)) := subsingleton_spec_witt p k
  intro x
  let t : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_specialization p k θ) x t (Subsingleton.elim _ _)
  exact ⟨z, hz⟩

/-- The Frobenius graph ideal has no lift that is flat over the first
Witt Legendre factor. -/
theorem legendreFrobeniusGraph_ideal_nonlift [IsAlgClosed k]
    (hp₂ : p ≠ 2) (θ θ' : W₂) (hθ' : red θ' = frobenius k p (red θ))
    (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
    (hH : (OddLegendre.cubic (red θ) ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (D : (product θ θ').IdealSheafData)
    (hD : D.comap (productSpecialization p k θ θ' hθ') =
      (relativeFrobeniusGraph p k (red θ)).ker)
    (hFlat : Flat (D.subschemeι ≫ pullback.fst (family θ).map (family θ').map)) : False := by
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  let : IsProper (family (frobenius k p (red θ))).map :=
    (isElliptic_family_frobenius p k hp₂ (red θ) h₀ h₁).1
  let : IsClosedImmersion (relativeFrobeniusGraph p k (red θ)) :=
    isClosedImmersion_relativeFrobeniusGraph p k (red θ)
  let : SmoothOfRelativeDimension 1 (family θ).map :=
    (isElliptic_family_witt p k hp₂ θ h₀ h₁).2.1
  let : Smooth (family θ).map := SmoothOfRelativeDimension.smooth 1 _
  let : Flat (D.subschemeι ≫ pullback.fst (family θ).map (family θ').map) := hFlat
  let : Flat (D.subschemeι ≫ productProjection θ θ') := by
    rw [← Category.assoc]
    infer_instance
  obtain ⟨j, hj⟩ := exists_isPullback_of_comap_eq_ker (relativeFrobeniusGraph p k (red θ)) D hD
  exact relativeFrobeniusGraph_nonlift p k hp₂ θ θ' hθ' h₀ h₁ hH D.subschemeι j hj

#print axioms isIntegral_fibre_of_isElliptic
#print axioms exists_isPullback_of_comap_eq_ker
#print axioms legendreFrobeniusGraph_ideal_nonlift

end HartshorneC.OddGraph
