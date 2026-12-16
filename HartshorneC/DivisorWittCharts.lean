module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.RingHom.Etale

/-! Affine parameter charts of a smooth curve over a field. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace HartshorneC.WittCurve

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k))

/-- The structural algebra on regular functions on an open of a curve over
a field. -/
@[instance_reducible] def parameterChartAlgebra (U : C.Opens) : Algebra k Γ(C, U) :=
  (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ U (by simp)).hom).toAlgebra

private theorem etale_parameter_of_standard_chart (U : C.Opens)
    (hs : RingHom.IsStandardSmoothOfRelativeDimension 1 (p.appLE ⊤ U le_top).hom) :
    let : Algebra k Γ(C, U) := parameterChartAlgebra p U
    ∃ g : Polynomial k →ₐ[k] Γ(C, U), g.Etale := by
  let : Algebra k Γ(C, U) := parameterChartAlgebra p U
  have hs' : RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap k Γ(C, U)) := by
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).cancel_left_isIso
      (Scheme.ΓSpecIso (.of k)).inv (p.appLE ⊤ U le_top) |>.mpr hs
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k Γ(C, U) := hs'.toAlgebra
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial
    (n := 1) (R := k) (S := Γ(C, U))
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  refine ⟨g.comp e.toAlgHom, ?_⟩
  exact (RingHom.Etale.respectsIso.cancel_left_isIso e.toRingEquiv.toCommRingCatIso.hom
    (CommRingCat.ofHom g.toRingHom)).mpr hg

/-- A smooth curve has an affine neighborhood at every point whose ring of
regular functions is étale over a polynomial ring in one variable. -/
theorem exists_affine_etale_parameter [SmoothOfRelativeDimension 1 p] (x : C) :
    ∃ (U : C.Opens), IsAffineOpen U ∧ x ∈ U ∧
      let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      ∃ g : Polynomial k →ₐ[k] Γ(C, U), g.Etale := by
  obtain ⟨V, hV, U, hU, hx, hUV, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := p) x
  have hVtop : V = ⊤ := by
    refine top_unique fun y _ => ?_
    have hpx : p x ∈ V := hUV hx
    exact (Subsingleton.elim (p x) y) ▸ hpx
  subst V
  exact ⟨U, hU, hx, etale_parameter_of_standard_chart p U hs⟩

/-- The parameter chart can be taken to be a basic open inside any given
affine neighborhood. -/
theorem exists_basic_etale_parameter [SmoothOfRelativeDimension 1 p] {W : C.Opens}
    (hW : IsAffineOpen W) {x : C} (hx : x ∈ W) :
    ∃ r : Γ(C, W), x ∈ C.basicOpen r ∧
      let : Algebra k Γ(C, C.basicOpen r) := parameterChartAlgebra p _
      ∃ g : Polynomial k →ₐ[k] Γ(C, C.basicOpen r), g.Etale := by
  let f := (p.appLE ⊤ W le_top).hom
  have hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) f :=
    HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension 1) p inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ le_top
  obtain ⟨s, hs, hloc⟩ := (RingHom.locally_iff_isLocalization
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)) f).mp hsm
  have hcover := hW.self_le_iSup_basicOpen_iff.mpr hs
  obtain ⟨⟨r, hr⟩, hxr⟩ := Opens.mem_iSup.mp (hcover hx)
  let : IsLocalization.Away r Γ(C, C.basicOpen r) := hW.isLocalization_basicOpen r
  have h := hloc r hr Γ(C, C.basicOpen r)
  apply Exists.intro r
  refine ⟨hxr, etale_parameter_of_standard_chart p _ ?_⟩
  have he : p.appLE ⊤ W le_top ≫ C.presheaf.map (homOfLE (C.basicOpen_le r)).op =
      p.appLE ⊤ (C.basicOpen r) le_top := Scheme.Hom.appLE_map p le_top _
  exact (congrArg CommRingCat.Hom.hom he) ▸ h

/-- For a closed immersion of the curve, the affine parameter chart can
be obtained by a single basic open restriction in the ambient scheme.
The ambient scheme can itself be a thickening of a projective space. -/
theorem exists_ambient_basic_etale_parameter [SmoothOfRelativeDimension 1 p]
    {T : Scheme.{u}} (j : C ⟶ T) [IsClosedImmersion j]
    {W : T.Opens} (hW : IsAffineOpen W) {x : C} (hx : j x ∈ W) :
    ∃ s : Γ(T, W), j x ∈ T.basicOpen s ∧
      let : Algebra k Γ(C, j ⁻¹ᵁ T.basicOpen s) := parameterChartAlgebra p _
      ∃ g : Polynomial k →ₐ[k] Γ(C, j ⁻¹ᵁ T.basicOpen s), g.Etale := by
  obtain ⟨r, hr, hg⟩ := exists_basic_etale_parameter p (hW.preimage j) (W := j ⁻¹ᵁ W) hx
  obtain ⟨s, hs⟩ := j.app_surjective W hW r
  have hpre : j ⁻¹ᵁ T.basicOpen s = C.basicOpen r := by rw [Scheme.preimage_basicOpen, hs]
  refine ⟨s, ?_, ?_⟩
  · change x ∈ j ⁻¹ᵁ T.basicOpen s
    exact hpre.ge hr
  · rw [hpre]
    exact hg

#print axioms exists_affine_etale_parameter
#print axioms exists_ambient_basic_etale_parameter

end HartshorneC.WittCurve
