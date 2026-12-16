module

public import HartshorneC.IncidenceGeoCotangent
public import HartshorneC.IncidenceBertiniIntersectionTopology

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 800000 in
/-- At each projective prime on a smooth space curve, the raw homogeneous
coordinate vector in any field containing the prime quotient admits two
independent gradients from its projective ideal in all sufficiently large degrees. -/
theorem incidenceGeo_smoothCurveDirections_primePoint {k K : Type} [Field k] [Field K]
    {C : Scheme} (i : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3)]
    (x : polynomialP3 (.of k))
    (hx : idealOfClosedSubscheme (grading k) i ≤
      (show ProjectiveSpectrum (grading k) from x).asHomogeneousIdeal.toIdeal)
    (ρ : projectivePointRing x →+* K) (hρ : Function.Injective ρ) :
    let ψ : Poly k →+* K := ρ.comp (Ideal.Quotient.mk _)
    let f := ψ.comp MvPolynomial.C
    let v : Fin 4 → K := fun j => ψ (X j)
    ∃ B : ℕ, ∀ D ≥ B, ∃ G : Fin 2 → grading k D,
      (∀ a, (G a : Poly k) ∈ idealOfClosedSubscheme (grading k) i) ∧
      LinearIndependent K (fun a l => eval₂ f v (pderiv l (G a : Poly k))) := by
  let ψ : Poly k →+* K := ρ.comp (Ideal.Quotient.mk _)
  let f := ψ.comp MvPolynomial.C
  let v : Fin 4 → K := fun j => ψ (X j)
  obtain ⟨j, hj⟩ := exists_projectivePointRing_coordinate_ne_zero x
  have hv : v j ≠ 0 := by
    intro he
    exact hj (hρ (he.trans (map_zero ρ).symm))
  let a := v j
  let z (l : Fin 3) := a⁻¹ * v (j.succAbove l)
  have he : v = a • j.insertNth 1 z := by
    funext l
    rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨r, rfl⟩
    · simp [a]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, z]
      rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
  have hψ : eval₂Hom f v = ψ := by
    apply MvPolynomial.ringHom_ext <;> intro l <;> simp [f, v]
  let τ := chartPresentation i j
  have hker : RingHom.ker τ ≤ RingHom.ker (eval₂Hom f z) := by
    intro g hg
    obtain ⟨d, F, hF, hgF⟩ :=
      (incidenceGeo_exists_dehomogeneousIdeal i j g).mp hg
    have hz : ψ (F : Poly k) = 0 := by
      change ρ (Ideal.Quotient.mk _ (F : Poly k)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hx hF), map_zero]
    have hn : (F : Poly k).IsHomogeneous (d • 1) := F.property
    rw [← hψ, he] at hz
    change eval₂ f (a • j.insertNth 1 z) (F : Poly k) = 0 at hz
    rw [← eval_map, (hn.map f).eval_smul, eval_map] at hz
    change eval₂ f z g = 0
    rw [← hgF, eval₂_dehomCoeff]
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hv)
  let hs := chartPresentation_surjective i j
  let point := τ.liftOfSurjective hs ⟨eval₂Hom f z, hker⟩
  have hpoint : point.comp τ = eval₂Hom f z := τ.liftOfSurjective_comp hs _
  have hf : point.comp (τ.comp MvPolynomial.C) = f := by
    ext r
    change point (τ (MvPolynomial.C r)) = _
    rw [← RingHom.comp_apply point τ, hpoint, eval₂Hom_C]
  have hz : (fun l => point (τ (X l))) = z := by
    funext l
    rw [← RingHom.comp_apply point τ, hpoint, eval₂Hom_X']
  obtain ⟨B, hB⟩ := incidenceGeo_smoothCurveDirections i j point
  refine ⟨B, fun D hD => ?_⟩
  obtain ⟨G, hG, hli⟩ := hB D hD
  change LinearIndependent K
    (fun r l => eval₂ (point.comp (τ.comp MvPolynomial.C))
      (j.insertNth 1 (fun t => point (τ (X t)))) (pderiv l (G r : Poly k))) at hli
  rw [hf, hz] at hli
  refine ⟨G, hG, ?_⟩
  change LinearIndependent K (fun r l => eval₂ f v (pderiv l (G r : Poly k)))
  have heval (r : Fin 2) (l : Fin 4) :
      eval₂ f v (pderiv l (G r : Poly k)) =
        a ^ (D - 1) * eval₂ f (j.insertNth 1 z) (pderiv l (G r : Poly k)) := by
    have hh : (G r : Poly k).IsHomogeneous D := (G r).property
    rw [he, ← eval_map, (hh.pderiv.map f).eval_smul, eval_map]
  simp_rw [heval]
  exact hli.units_smul (fun _ => Units.mk0 _ (pow_ne_zero (D - 1) hv))

end HartshorneC
