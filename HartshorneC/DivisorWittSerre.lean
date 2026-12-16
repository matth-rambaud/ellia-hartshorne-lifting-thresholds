module

public import HartshorneC.DivisorWittCech
public import HartshorneC.SmoothDimension
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.YonedaNondegenerateExt
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SmoothDualizingModule
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerDegreeOne

/-! Serre duality detects a degree-one normal discrepancy on a smooth
proper curve by its contractions with module morphisms to `Ω¹`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open HartshorneC.Cech Stacks.Duality

namespace HartshorneC.WittCurve

universe u

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
variable {F : X.Modules} [F.IsQuasicoherent]

/-- In dimension one, morphisms to the dualizing module already detect
individual degree-one cohomology classes. The test comes from the
nondegenerate Yoneda pairing, using `Ext⁰(F, ω) = Hom(F, ω)`. -/
theorem extOne_eq_zero_of_dualizing_tests
    (hCM : IsCohenMacaulay X) (hequi : Equidimensional X) (hdim : topologicalKrullDim X = 1)
    (ξ : Ext.{u} X.unitModule F 1)
    (h : ∀ t : F ⟶ dualizingModule p, ξ.comp (Ext.mk₀ t) (add_zero 1) = 0) : ξ = 0 := by
  by_contra hξ
  obtain ⟨β, hβ⟩ := exists_ext_comp_ne_zero_of_ne_zero p hCM hequi 1 hdim F 0 1 (add_zero 1) ξ hξ
  obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective _ _).surjective β
  exact hβ (h t)

/-- A degree-one class represented by a cocycle vanishes when all its
contractions with the dualizing module are coboundaries. -/
theorem cocycleClass_eq_zero_of_dualizing_coboundaries
    (hCM : IsCohenMacaulay X) (hequi : Equidimensional X) (hdim : topologicalKrullDim X = 1)
    {J : Type u} (V : J → X.Opens) (hV : ⊤ ≤ iSup V)
    (q : ∀ a b, (sections (V a ⊓ V b)).obj F) (hq : Cocycle V F q)
    (h : ∀ t : F ⟶ dualizingModule p,
      ∃ s : ∀ a, (sections (V a)).obj (dualizingModule p),
        ∀ a b, diff V s a b = (sections _).map t (q a b)) :
    cocycleClass hV hq = 0 := by
  apply extOne_eq_zero_of_dualizing_tests p hCM hequi hdim
  intro t
  rw [← cocycleClass_map hV t hq]
  exact (cocycleClass_eq_zero_iff hV (cocycle_map t hq)).mpr (h t)

/-- The dualizing module of a smooth proper curve is its sheaf of relative
one-forms. -/
def smoothCurveDualizingIso [SmoothOfRelativeDimension 1 p] :
    dualizingModule p ≅ Scheme.Hom.relativeDifferentials p :=
  (nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth p 1).2.some ≪≫
    (_root_.SheafOfModules.algebras _ (Scheme.Hom.relativeDifferentials p)).exteriorPowerOneIso

/-- On a smooth proper curve, a discrepancy with coboundary contractions
against all global differential-valued tests is itself a coboundary on the
same cover. -/
theorem cocycleClass_eq_zero_of_differential_coboundaries [Nonempty X]
    [SmoothOfRelativeDimension 1 p] {J : Type u} (V : J → X.Opens) (hV : ⊤ ≤ iSup V)
    (q : ∀ a b, (sections (V a ⊓ V b)).obj F) (hq : Cocycle V F q)
    (h : ∀ t : F ⟶ Scheme.Hom.relativeDifferentials p,
      ∃ s : ∀ a, (sections (V a)).obj (Scheme.Hom.relativeDifferentials p),
        ∀ a b, diff V s a b = (sections _).map t (q a b)) :
    cocycleClass hV hq = 0 := by
  have := SmoothOfRelativeDimension.smooth 1 p
  apply cocycleClass_eq_zero_of_dualizing_coboundaries p (HartshorneC.smooth_over_field_CM p)
    (HartshorneC.smooth_equidimensional 1 p) (HartshorneC.smooth_dimension 1 p) V hV q hq
  intro t
  let e := smoothCurveDualizingIso p
  obtain ⟨s, hs⟩ := h (t ≫ e.hom)
  refine ⟨fun a => (sections (V a)).map e.inv (s a), fun a b => ?_⟩
  rw [diff_map, hs, ← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The differential-valued trace tests produce a correction of the
original cocycle. This holds for arbitrary, possibly non-acyclic, covers. -/
theorem exists_correction_of_differential_coboundaries [Nonempty X]
    [SmoothOfRelativeDimension 1 p] {J : Type u} (V : J → X.Opens) (hV : ⊤ ≤ iSup V)
    (q : ∀ a b, (sections (V a ⊓ V b)).obj F) (hq : Cocycle V F q)
    (h : ∀ t : F ⟶ Scheme.Hom.relativeDifferentials p,
      ∃ s : ∀ a, (sections (V a)).obj (Scheme.Hom.relativeDifferentials p),
        ∀ a b, diff V s a b = (sections _).map t (q a b)) :
    ∃ η : ∀ a, (sections (V a)).obj F, ∀ a b, diff V η a b = q a b :=
  (cocycleClass_eq_zero_iff hV hq).mp
    (cocycleClass_eq_zero_of_differential_coboundaries p V hV q hq h)

#print axioms extOne_eq_zero_of_dualizing_tests
#print axioms cocycleClass_eq_zero_of_differential_coboundaries
#print axioms exists_correction_of_differential_coboundaries

end HartshorneC.WittCurve
