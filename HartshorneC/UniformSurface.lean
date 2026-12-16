module

public import HartshorneC.DivisorVanishingSmoothForm
public import HartshorneC.DivisorUniformField
public import HartshorneC.IncidenceCartierAmbient
public import HartshorneC.PinchCurveTwist

/-! The canonical class of the marked hypersurface and the uniform
vanishing for its union of lines. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.Duality
open Stacks.AlgebraicGeometry.ProjTwistFunctor (twistFunctor)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf twistSheafOfModules)

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d}

theorem surfaceCanonical (q : grading k d) (hq : (q : Poly k) ≠ 0)
    [SmoothOfRelativeDimension 2 (surfaceMap q)] :
    Nonempty (dualizingModule (surfaceMap q) ≅
      embeddedTwist (projectiveHypersurfaceι q) ((d : ℤ)-4)) := by
  let i := projectiveHypersurfaceι q
  let f := surfaceMap q
  let f' := i ≫ projToSpecCoeff k 3
  have he : f' = f := by unfold f' f surfaceMap; rw [projToSpecCoeff_eq_projModelToSpec]
  have : SmoothOfRelativeDimension (1+1) f' := he.symm ▸
    (inferInstanceAs (SmoothOfRelativeDimension 2 f))
  have hi : immersionIdeal i ≅ twistingSheaf (grading k) (-(d : ℤ)) :=
    immersionIdealIsoOfForm k 3 d q hq
  have hc := hypersurfaceCanonicalIso k 1 i (d : ℤ) hi
  change Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials f') 2 ≅
    embeddedTwist i ((d : ℤ)-3-1) at hc
  rw [he, show (d : ℤ)-3-1 = (d : ℤ)-4 by omega] at hc
  obtain ⟨e⟩ :=
    (nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth f 2).2
  exact ⟨e ≪≫ hc⟩

theorem LabelledSurface.union_vanishing (F : LabelledSurface D q)
    (hv : Subsingleton (Ext.{0} (polynomialP3 (.of k)).unitModule
      (twistSheafOfModules (grading k)
        (immersionIdeal (F.unionIdeal.subschemeι ≫ projectiveHypersurfaceι q)) ((d : ℤ)-4)) 1)) :
    Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule F.unionTwist 1) := by
  let i := projectiveHypersurfaceι q
  let f := surfaceMap q
  have : SmoothOfRelativeDimension 2 f := F.surface.smooth
  have : Nonempty (projectiveHypersurface q) := F.surface.nonempty
  have : IsEffectiveCartierDivisor F.unionIdeal := F.unionIdeal_cartier
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  obtain ⟨e⟩ := surfaceCanonical q F.surface.nonzero
  have hh := subsingleton_ext_unit_relativeIdeal_twist k 3 (by decide)
    i F.unionIdeal.subschemeι (-(d : ℤ)) ((d : ℤ)-4)
    (immersionIdealIsoOfForm k 3 d q F.surface.nonzero) hv
  exact subsingleton_ext_unit_invertibleSheaf_of_ideal_dualizing_twist f
    (smooth_over_field_CM f) (smooth_equidimensional 2 f) (smooth_dimension 2 f)
    F.unionIdeal _ e hh

/-- Only the original ambient configuration enters the bound, even though
the equation of the surface can be chosen over any extension field. -/
theorem Configuration.eventually_union_vanishing (D : Configuration ι) :
    ∃ b : ℕ, ∀ (K : Type) [Field K] (η : k →+* K) (d : ℕ) (_ : b ≤ d)
      (q : grading K d) (F : LabelledSurface (D.baseExtend η) q),
      Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule F.unionTwist 1) := by
  obtain ⟨b,hb⟩ := exists_subsingleton_ext_unit_idealSheaf_twist_fieldExtension k 3 D.ambientUnionIdeal
  refine ⟨(b+4).toNat, ?_⟩
  intro K _ η d hd q F
  let i := (D.ambientUnionIdeal.comap (modRed η)).subschemeι
  let j := F.unionIdeal.subschemeι ≫ projectiveHypersurfaceι q
  have he : i.ker = j.ker := by
    unfold i; rw [Scheme.IdealSheafData.ker_subschemeι]
    exact F.ambientUnionIdeal_eq D η
  let T := twistFunctor (grading K) ((d : ℤ) - 4)
  have hv := hb ((d : ℤ)-4) (by omega) K η
  apply F.union_vanishing
  exact subsingleton_ext_of_iso_target _ (T.mapIso (immersionIdealIsoOfKernelEq i j he)) 1 hv

end HartshorneC
