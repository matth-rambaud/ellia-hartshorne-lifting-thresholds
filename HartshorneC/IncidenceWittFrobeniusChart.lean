module

public import HartshorneC.DivisorWittParameterChart
public import HartshorneC.IncidenceWittFrobenius

/-! Étale parameter frames and square decompositions on affine opens and their
affine restrictions. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace HartshorneC.WittCurve

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) {U W : C.Opens}

/-- A parameter on an open restricts as a polynomial-algebra homomorphism
on any smaller open. -/
def restrictEtaleParameter (h : W ≤ U)
    (g : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      Polynomial k →ₐ[k] Γ(C, U)) :
    let : Algebra k Γ(C, W) := parameterChartAlgebra p W
    Polynomial k →ₐ[k] Γ(C, W) := by
  let : Algebra k Γ(C, U) := parameterChartAlgebra p U
  let : Algebra k Γ(C, W) := parameterChartAlgebra p W
  refine { toRingHom := (restrictFunction h).comp g.toRingHom
           commutes' := fun a => ?_ }
  change restrictFunction h (g (algebraMap k (Polynomial k) a)) = algebraMap k Γ(C, W) a
  rw [g.commutes]
  have he := Scheme.Hom.appLE_map p (U := ⊤) (V := U) le_top (homOfLE h).op
  exact congrArg (fun f => f ((Scheme.ΓSpecIso (.of k)).inv a)) he

/-- The restricted parameter is the restriction of the original section. -/
@[simp] theorem restrictEtaleParameter_X (h : W ≤ U)
    (g : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      Polynomial k →ₐ[k] Γ(C, U)) :
    let : Algebra k Γ(C, U) := parameterChartAlgebra p U
    let : Algebra k Γ(C, W) := parameterChartAlgebra p W
    restrictEtaleParameter p h g Polynomial.X = restrictFunction h (g Polynomial.X) := rfl

/-- Étaleness of a parameter persists on an affine restriction. -/
theorem restrictEtaleParameter_etale (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ U)
    (g : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      Polynomial k →ₐ[k] Γ(C, U))
    (hg : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      g.Etale) :
    let : Algebra k Γ(C, W) := parameterChartAlgebra p W
    (restrictEtaleParameter p h g).Etale := by
  let : Algebra k Γ(C, U) := parameterChartAlgebra p U
  let : Algebra k Γ(C, W) := parameterChartAlgebra p W
  have he : Spec.map (C.presheaf.map (homOfLE h).op) =
      hW.isoSpec.inv ≫ C.homOfLE h ≫ hU.isoSpec.hom := by
    rw [Iso.eq_inv_comp]
    exact Scheme.Opens.toSpecΓ_SpecMap_presheaf_map W U h
  have hres : Etale (Spec.map (C.presheaf.map (homOfLE h).op)) := by
    rw [he]
    infer_instance
  exact RingHom.Etale.stableUnderComposition g.toRingHom (restrictFunction h)
    hg (HasRingHomProperty.Spec_iff.mp hres)

/-- The differential of a chosen affine étale parameter is a basis, and the
same parameter gives a square decomposition for each regular function. -/
theorem exists_etale_parameter_frame_and_squares [CharP k 2] [PerfectRing k 2]
    (hU : IsAffineOpen U)
    (g : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      Polynomial k →ₐ[k] Γ(C, U))
    (hg : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      g.Etale) :
    let : Algebra k Γ(C, U) := parameterChartAlgebra p U
    ∃ E : Γ(Scheme.Hom.relativeDifferentials p, U) ≃ₗ[Γ(C, U)] Γ(C, U),
      differentialCoefficient p E (g Polynomial.X) = 1 ∧
      ∀ a : Γ(C, U), ∃ x y : Γ(C, U), a = x ^ 2 + g Polynomial.X * y ^ 2 := by
  let : Algebra k Γ(C, U) := parameterChartAlgebra p U
  let : Algebra (Polynomial k) Γ(C, U) := g.toRingHom.toAlgebra
  let : Algebra.Etale (Polynomial k) Γ(C, U) := hg.toAlgebra
  let : Algebra Γ(Spec (.of k), ⊤) Γ(C, U) := (p.appLE ⊤ U le_top).hom.toAlgebra
  let f := geometricEtaleParameter p g
  have hf : f.toRingHom.Etale :=
    (RingHom.Etale.respectsIso.cancel_left_isIso
      (Polynomial.mapEquiv (specFieldEquiv (k := k))).toCommRingCatIso.hom
      (CommRingCat.ofHom g.toRingHom)).mpr hg
  have hparam : f Polynomial.X = g Polynomial.X := by
    change g (Polynomial.map (specFieldEquiv (k := k)).toRingHom Polynomial.X) = _
    rw [Polynomial.map_X]
  obtain ⟨E, hE, -⟩ := exists_affineEtaleDifferentialCoordinates p ⊤ U
    le_top (isAffineOpen_top _) hU f hf
  refine ⟨E, ?_, ?_⟩
  · rw [← hparam]
    exact hE
  · intro a
    rcases subsingleton_or_nontrivial Γ(C, U) with hs | hn
    · exact ⟨0, 0, Subsingleton.elim _ _⟩
    · let : CharP Γ(C, U) 2 := charP_of_injective_ringHom ((algebraMap k Γ(C, U)).injective) 2
      exact square_decomposition_of_etale (k := k) a

/-- On an affine restriction, the restricted parameter gives a frame and a
square decomposition even when the smaller open has several components. -/
theorem exists_restricted_etale_parameter_frame_and_squares [CharP k 2] [PerfectRing k 2]
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ U)
    (g : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      Polynomial k →ₐ[k] Γ(C, U))
    (hg : let : Algebra k Γ(C, U) := parameterChartAlgebra p U
      g.Etale) :
    let : Algebra k Γ(C, U) := parameterChartAlgebra p U
    ∃ E : Γ(Scheme.Hom.relativeDifferentials p, W) ≃ₗ[Γ(C, W)] Γ(C, W),
      differentialCoefficient p E (restrictFunction h (g Polynomial.X)) = 1 ∧
      ∀ a : Γ(C, W), ∃ x y : Γ(C, W), a = x ^ 2 + restrictFunction h (g Polynomial.X) * y ^ 2 :=
  by
    simpa only [restrictEtaleParameter_X] using
      (exists_etale_parameter_frame_and_squares p hW (restrictEtaleParameter p h g)
        (restrictEtaleParameter_etale p hU hW h g hg))

#print axioms restrictEtaleParameter_etale
#print axioms exists_etale_parameter_frame_and_squares
#print axioms exists_restricted_etale_parameter_frame_and_squares

end HartshorneC.WittCurve
