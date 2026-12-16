module
public import HartshorneC.GeoTransfer
public import HartshorneC.OddPrimeSquare

/-! Transfer an embedded lift from the high Cartier twist to the original curve. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit
open AlgebraicGeometry.ProjectiveSpectrum.Proj
namespace HartshorneC.Geo
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
variable {p : ℕ} [Fact p.Prime] {Y : Scheme}

theorem combine_on_surface {d : ℕ} (a : grading (ZMod p) d)
    (hd : 0 < d) (ha : (a : Poly (ZMod p)) ≠ 0)
    [Nonempty (projectiveHypersurface a)] [SmoothOfRelativeDimension 2 (surfaceMap a)]
    (t : Y ⟶ projectiveHypersurface a) [IsClosedImmersion t]
    [IsEffectiveCartierDivisor t.ker]
    (hv : Subsingleton (Ext.{0} (projectiveHypersurface a).unitModule (invertibleSheaf t.ker) 1)) :
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ n : ℕ, 0 < n → ∀ r : ZMod (p ^ n) →+* ZMod p,
        HasFlatEmbeddedLift i (CommRingCat.ofHom r) →
        HasFlatEmbeddedLift ((t ≫ projectiveHypersurfaceι a) ≫
          (projectiveModelIso (.of (ZMod p))).inv) (CommRingCat.ofHom r) := by
  have : Smooth (surfaceMap a) := SmoothOfRelativeDimension.smooth 2 _
  have : GeometricallyIntegral (surfaceMap a) := Full.geometricallyIntegral_smooth_projectiveHypersurface a ha
  obtain ⟨m,C,_,hn,hC,hsm,hg,⟨e⟩,hres⟩ := exists_pinch_curve_of_cartier a hd ha t.ker 0
  let j := C.subschemeι ≫ projectiveHypersurfaceι a
  let i := j ≫ (projectiveModelIso (.of (ZMod p))).inv
  have hi : i ≫ structureMap (.of (ZMod p)) = C.subschemeι ≫ surfaceMap a := by
    unfold i j surfaceMap
    rw [Category.assoc, projectiveModelIso_inv_structure, Category.assoc]
  refine ⟨C.subscheme,i,hn,by unfold i j; infer_instance,hi.symm ▸ hsm,hi.symm ▸ hg,?_⟩
  intro n hn' r h
  have hj : IsPullback (𝟙 _) j j (modRed (RingHom.id (ZMod p))) := by
    rw [modRed_id]
    exact IsPullback.id_horiz j
  have hπ : (PadicInt.toZMod : ℤ_[p] →+* ZMod p) p = 0 := by rw [map_natCast, CharP.cast_eq_zero]
  exact from_trunc hn' r hπ (transfer_trunc PadicInt.irreducible_p hn' _ (ZMod.ringHom_surjective _)
    hπ a ha t hv C _ e (hres _ (RingHom.id _) j (𝟙 _) hj) (to_trunc hn' r hπ h))

@[expose] def HasContainingSurfaces (i : Y ⟶ polynomialP3 (.of (ZMod p))) : Prop :=
  ∀ N : ℕ, ∃ d : ℕ, ∃ q : grading (ZMod p) d, N ≤ d ∧ (q : Poly (ZMod p)) ≠ 0 ∧
    SmoothOfRelativeDimension 2 (surfaceMap q) ∧
    ∃ j : Y ⟶ projectiveHypersurface q, j ≫ projectiveHypersurfaceι q = i

theorem combine [Nonempty Y] (i : Y ⟶ P3 (.of (ZMod p))) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p)))]
    (h : HasContainingSurfaces (i ≫ (projectiveModelIso (.of (ZMod p))).hom)) :
    ∃ (C : Scheme) (j : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion j ∧
      SmoothOfRelativeDimension 1 (j ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (j ≫ structureMap (.of (ZMod p))) ∧
      ∀ n : ℕ, 0 < n → ∀ r : ZMod (p ^ n) →+* ZMod p,
        HasFlatEmbeddedLift j (CommRingCat.ofHom r) → HasFlatEmbeddedLift i (CommRingCat.ofHom r) := by
  let f := i ≫ (projectiveModelIso (.of (ZMod p))).hom
  have : IsClosedImmersion f := by unfold f; infer_instance
  have : SmoothOfRelativeDimension 1 (f ≫ projToSpecCoeff (ZMod p) 3) := by
    unfold f
    rw [projToSpecCoeff_eq_projModelToSpec, Category.assoc, projectiveModelIso_hom_structure]
    infer_instance
  obtain ⟨N,hN⟩ := exists_subsingleton_ext_unit_invertibleSheaf_of_smooth_curve (ZMod p) f
  obtain ⟨d,a,hd,ha,hsm,t,ht⟩ := h (N+1)
  have : Nonempty (projectiveHypersurface a) := Nonempty.map t inferInstance
  have : IsClosedImmersion (t ≫ projectiveHypersurfaceι a) := ht.symm ▸ ‹IsClosedImmersion f›
  have : IsClosedImmersion t := IsClosedImmersion.of_comp t (projectiveHypersurfaceι a)
  have : SmoothOfRelativeDimension 2 (projectiveHypersurfaceι a ≫ projToSpecCoeff (ZMod p) 3) := by
    rw [projToSpecCoeff_eq_projModelToSpec]; exact hsm
  have : SmoothOfRelativeDimension 1 (t ≫ surfaceMap a) := by
    rw [surfaceMap, ← Category.assoc, ht, Category.assoc, projectiveModelIso_hom_structure]
    infer_instance
  have : IsEffectiveCartierDivisor t.ker := isEffectiveCartierDivisor_of_smooth_curve_closedImmersion (surfaceMap a) t
  have : SmoothOfRelativeDimension 2 ((formZeroScheme (ZMod p) 3 d a).subschemeι ≫ projToSpecCoeff (ZMod p) 3) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 (projectiveHypersurfaceι a ≫ projToSpecCoeff (ZMod p) 3))
  have hv := hN d (by omega) a ha t ht
  have hc := combine_on_surface a (by omega) ha t hv
  rw [ht, Category.assoc, Iso.hom_inv_id, Category.comp_id] at hc
  exact hc

#print axioms combine
end HartshorneC.Geo
