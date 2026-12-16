module

public import HartshorneC.OddGraphFibre
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
public import StacksFrontier.AlgebraicGeometry.TwoAffineCech.FibreDims

/-!
# Cohomology of the graph divisor on a fibre

On a field-valued fibre, the zero divisor of a pointed elliptic family
is the reduced rational point of the section. Its invertible sheaf has
one-dimensional global sections and vanishing higher cohomology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ModuliEllipticCurves
open Stacks.Divisors Stacks.FibreCohomology

namespace HartshorneC.OddGraph

universe u

private theorem isIso_globalSections_zeroDivisor {K : Type u} [Field K]
    (F : PointedFamily (Spec (.of K))) [IsSeparated F.map] :
    IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (F.zeroDivisor.subschemeι ≫ F.map).appTop) := by
  let g := F.zeroDivisor.subschemeι ≫ F.map
  let : IsIso g := F.isIso_zeroDivisor_subschemeι_comp_map
  change IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop)
  rw [← Scheme.Γ_map_op]
  exact ((Scheme.ΓSpecIso (.of K)).symm ≪≫ Scheme.Γ.mapIso (asIso g).op).isIso_hom

/-- The divisor sheaf of the section has degree one. -/
theorem invertibleCurveDegree_zeroDivisor {K : Type u} [Field K] (F : PointedFamily (Spec (.of K)))
    [IsProper F.map] [SmoothOfRelativeDimension 1 F.map]
    (h₀ : Module.finrank K (structureSheafCohomology F.map 0) = 1)
    (hdim : topologicalKrullDim F.total ≤ 1) :
    invertibleCurveDegree K F.map hdim (divisorSheaf F.zeroDivisor) = 1 := by
  let : IsIntegral F.total := GenusOne.isIntegral F.map h₀
  let := isIso_globalSections_zeroDivisor F
  rw [invertibleCurveDegree_divisorSheaf_eq_finrank_globalSections]
  exact_mod_cast finrank_globalSections_divisorSubscheme_eq_one K F.map F.zeroDivisor

/-- The zero divisor sheaf on a genus-one curve has one-dimensional
global sections and vanishing higher cohomology. -/
theorem cohomology_zeroDivisor_over_field {K : Type u} [Field K] (F : PointedFamily (Spec (.of K)))
    [IsProper F.map] [SmoothOfRelativeDimension 1 F.map]
    (h₀ : Module.finrank K (structureSheafCohomology F.map 0) = 1) (hg : genus F.map = 1) :
    Module.finrank K (cohomologyOverField K F.map (divisorSheaf F.zeroDivisor) 0) = 1 ∧
      ∀ n : ℕ, 0 < n → IsZero (cohomologyOverField K F.map (divisorSheaf F.zeroDivisor) n) := by
  let B := AlgebraicClosure K
  let a := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let G := F.pullback a
  let b := pullback.fst F.map a
  have hb : IsPullback b G.map F.map a := IsPullback.of_hasPullback _ _
  let hGproper : IsProper G.map := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    hb (inferInstance : IsProper F.map)
  let hGsmooth : SmoothOfRelativeDimension 1 G.map :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      hb (inferInstance : SmoothOfRelativeDimension 1 F.map)
  have hG0 : Module.finrank B (structureSheafCohomology G.map 0) = 1 :=
    (finrank_structureSheafCohomology_baseChange K B b G.map F.map hb 0).trans h₀
  have hGg : genus G.map = 1 := (genus_baseChange K B b G.map F.map hb).trans hg
  let : IsIntegral G.total := @GenusOne.isIntegral B _ G.total G.map hGproper hGsmooth hG0
  let : IsCurve B G.map := @GenusOne.isCurve B _ G.total G.map hGproper hGsmooth hG0
  let e := F.zeroSheafPullbackIso a
  let D := G.zeroDivisor
  let L : G.total.Modules := divisorSheaf D
  let hDeff : IsEffectiveCartierDivisor D := @PointedFamily.isEffectiveCartierDivisor_zeroDivisor _ G
    (@IsProper.toIsSeparated _ _ _ hGproper) hGsmooth
  have hL : SheafOfModules.IsInvertible G.total.sheaf.obj G.total.ringCatSheaf.property L :=
    @Stacks.Divisors.isInvertible_divisorSheaf _ D hDeff
  let hdimG := (IsCurve.topologicalKrullDim_eq_one (k := B) (f := G.map)).le
  have hdegree := @invertibleCurveDegree_zeroDivisor B _ G hGproper hGsmooth hG0 hdimG
  have hG1 : IsZero (cohomologyOverField B G.map L 1) := by
    apply isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree
      B G.map L hL
    change 2 * (genus G.map : ℤ) - 1 ≤ invertibleCurveDegree B G.map hdimG (divisorSheaf G.zeroDivisor)
    rw [hGg, hdegree]
    norm_num
  have hrG1 : Module.finrank B (cohomologyOverField B G.map L 1) = 0 := by
    have := ModuleCat.subsingleton_of_isZero hG1
    exact Module.finrank_zero_of_subsingleton
  let : IsIso ((Scheme.ΓSpecIso (.of B)).inv ≫ (D.subschemeι ≫ G.map).appTop) :=
    @isIso_globalSections_zeroDivisor B _ G (@IsProper.toIsSeparated _ _ _ hGproper)
  let : IsIso ((Scheme.ΓSpecIso (.of B)).inv ≫ G.map.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (GenusOne.bijective_globalSectionsHom G.map hG0)
  have hGdim0 : Module.finrank B (cohomologyOverField B G.map L 0) = 1 := by
    have hr := euler_divisorSheaf_eq B G.map hdimG D
    have hD := finrank_globalSections_divisorSubscheme_eq_one B G.map D
    change (Module.finrank B (cohomologyOverField B G.map L 0) : ℤ) -
      Module.finrank B (cohomologyOverField B G.map L 1) = _ at hr
    rw [hrG1, hD, hGg] at hr
    omega
  let M := divisorSheaf F.zeroDivisor
  let : M.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible M
  have hdim (n : ℕ) :
      Module.finrank K (cohomologyOverField K F.map M n) =
        Module.finrank B (cohomologyOverField B G.map L n) :=
    (finrank_cohomologyOverField_baseChange_field K B b G.map F.map hb M n).symm.trans
      (finrank_cohomologyOverField_eq_of_iso B G.map e n)
  refine ⟨(hdim 0).trans hGdim0, ?_⟩
  let : IsCurve K F.map := GenusOne.isCurve F.map h₀
  have hdimF := (IsCurve.topologicalKrullDim_eq_one (k := K) (f := F.map)).le
  intro n hn
  obtain rfl | h := Nat.eq_or_lt_of_le hn
  · have : IsLocallyNoetherian F.total := LocallyOfFiniteType.isLocallyNoetherian F.map
    have : M.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible
      F.total M
    have := finiteDimensional_cohomologyOverField_of_isProper K F.map M 1
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (Module.finrank_zero_iff.mp ((hdim 1).trans hrG1))
  · exact isZero_cohomologyOverField_of_two_le' K F.map hdimF M n h

/-- The cohomology of the zero divisor sheaf on each residue-field fibre
of an elliptic family. -/
theorem fibreCohomology_zeroDivisor {S : Scheme.{u}} (E : PointedFamily S)
    (hE : E.IsElliptic) (t : S) :
    Module.finrank (S.residueField t) (fibreCohomology E.map (divisorSheaf E.zeroDivisor) t 0) = 1 ∧
      ∀ n : ℕ, 0 < n → IsZero (fibreCohomology E.map (divisorSheaf E.zeroDivisor) t n) := by
  let : IsProper E.map := hE.1
  let : SmoothOfRelativeDimension 1 E.map := hE.2.1
  let a := S.fromSpecResidueField t
  let F := E.pullback a
  have hProperF : IsProper F.map := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback E.map a) hE.1
  have hSmoothF : SmoothOfRelativeDimension 1 F.map :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback E.map a) hE.2.1
  let e := E.zeroSheafPullbackIso a
  obtain ⟨h0, hn⟩ := @cohomology_zeroDivisor_over_field (S.residueField t) inferInstance F hProperF hSmoothF
    (hE.2.2 t).1 (hE.2.2 t).2
  exact ⟨(finrank_cohomologyOverField_eq_of_iso (S.residueField t) F.map e 0).trans h0,
    fun n h => (hn n h).of_iso (cohomologyOverFieldIso (S.residueField t) F.map e n)⟩

/-- The affine-base lifting hypotheses for the divisor of the section of
an elliptic family, over each of its residue-field fibres. -/
theorem fibreCohomology_zeroDivisor_and_section_ne_zero {S : Scheme.{u}} (E : PointedFamily S)
    (hE : E.IsElliptic) (t : S) :
    Module.finrank (S.residueField t) (fibreCohomology E.map (divisorSheaf E.zeroDivisor) t 0) = 1 ∧
      Module.finrank (S.residueField t) (fibreCohomology E.map (divisorSheaf E.zeroDivisor) t 1) =
        0 ∧ pullbackGlobalSections (E.map.fiberι t) (divisorSheaf E.zeroDivisor)
          (divisorSheafGlobalSection E.zeroDivisor) ≠ 0 := by
  let : IsProper E.map := hE.1
  let : SmoothOfRelativeDimension 1 E.map := hE.2.1
  obtain ⟨h0, hn⟩ := fibreCohomology_zeroDivisor E hE t
  have := ModuleCat.subsingleton_of_isZero (hn 1 Nat.one_pos)
  exact ⟨h0, Module.finrank_zero_of_subsingleton,
    pullbackCanonicalSection_ne_zero E (IsPullback.of_hasPullback E.map (S.fromSpecResidueField t))⟩

/-- The same dimensions and nonvanishing hold after base change to any
field-valued point, in any Cartesian presentation of the fibre. -/
theorem fieldCohomology_pullback_zeroDivisor {S Z : Scheme.{u}} (E : PointedFamily S)
    (hE : E.IsElliptic) {K : Type u} [Field K] {a : Spec (.of K) ⟶ S}
    {j : Z ⟶ E.total} {q : Z ⟶ Spec (.of K)} (h : IsPullback j q E.map a) :
    Module.finrank K (cohomologyOverField K q
      ((Scheme.Modules.pullback j).obj (divisorSheaf E.zeroDivisor)) 0) = 1 ∧
      Module.finrank K (cohomologyOverField K q
        ((Scheme.Modules.pullback j).obj (divisorSheaf E.zeroDivisor)) 1) = 0 ∧
      pullbackGlobalSections j (divisorSheaf E.zeroDivisor)
        (divisorSheafGlobalSection E.zeroDivisor) ≠ 0 := by
  let : IsProper E.map := hE.1
  let : SmoothOfRelativeDimension 1 E.map := hE.2.1
  let L := divisorSheaf E.zeroDivisor
  have : L.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_of_isInvertible L
  let P := Scheme.SpecToEquivOfField K S a
  have hP : Spec.map P.2 ≫ S.fromSpecResidueField P.1 = a :=
    (Scheme.SpecToEquivOfField K S).left_inv a
  have hs : IsPullback j q E.map (Spec.map P.2 ≫ S.fromSpecResidueField P.1) :=
    hP.symm ▸ h
  have hdim := fun n => finrank_eq_of_isPullback E.map L P.1 P.2 j q hs
    ((Scheme.Modules.pullback j).obj L) (Iso.refl _) n
  obtain ⟨h0, h1, -⟩ := fibreCohomology_zeroDivisor_and_section_ne_zero E hE P.1
  exact ⟨(hdim 0).trans h0, (hdim 1).trans h1, pullbackCanonicalSection_ne_zero E h⟩

#print axioms invertibleCurveDegree_zeroDivisor
#print axioms cohomology_zeroDivisor_over_field
#print axioms fibreCohomology_zeroDivisor
#print axioms fibreCohomology_zeroDivisor_and_section_ne_zero
#print axioms fieldCohomology_pullback_zeroDivisor

end HartshorneC.OddGraph
