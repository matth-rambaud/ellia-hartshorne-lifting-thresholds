module
public import HartshorneC.GeoJets
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology
namespace HartshorneC.Geo
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {Y : Scheme} (i : Y ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
  [SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3)]

theorem ev_eval (x : Space k) (F : Poly k) :
    eval₂ ((ev x).comp C) (fun j => ev x (X j)) F = ev x F := by
  have he : eval₂Hom ((ev x).comp C) (fun j => ev x (X j)) = ev x := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp
  exact DFunLike.congr_fun he F

theorem on_curve (x : Space k)
    (hx : idealOfClosedSubscheme (grading k) i ≤ x.asHomogeneousIdeal.toIdeal) :
    let P := jets p (idealOfClosedSubscheme (grading k) i)
    ∃ g : Fin 2 → P.WeightedForm, Module.finrank (K x) (P.span g x) = 2 := by
  let I := idealOfClosedSubscheme (grading k) i
  let P := jets p I
  obtain ⟨B,hB⟩ := incidenceGeo_smoothCurveDirections_primePoint i x hx
    (algebraMap (projectivePointRing x) (K x)) (IsFractionRing.injective _ _)
  obtain ⟨G,hG,hli⟩ := hB (B * p + 1)
    ((Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos).trans (Nat.le_succ _))
  let g : Fin 2 → P.WeightedForm := fun a => ⟨B, G a, hG a⟩
  have hlin : LinearIndependent (K x) (fun a => P.jetAt (g a) x) := by
    change LinearIndependent (K x) (fun a l => eval₂ ((ev x).comp C)
      (fun j => ev x (X j)) (pderiv l (G a : Poly k))) at hli
    simp_rw [ev_eval] at hli
    exact hli
  exact ⟨g,(finrank_span_eq_card hlin).trans (Fintype.card_fin 2)⟩

omit [SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3)] in
theorem off_curve (x : Space k)
    (hx : ¬ idealOfClosedSubscheme (grading k) i ≤ x.asHomogeneousIdeal.toIdeal) :
    let P := jets p (idealOfClosedSubscheme (grading k) i)
    ∃ g : Fin 4 → P.WeightedForm, Module.finrank (K x) (P.span g x) = 4 := by
  let I := idealOfClosedSubscheme (grading k) i
  let P := jets p I
  have hI : I.IsHomogeneous (grading k) :=
    Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.idealOfClosedSubscheme_isHomogeneous _ i
  obtain ⟨F,hF,hxF⟩ := Set.not_subset.mp (show ¬ (I : Set (Poly k)) ⊆
    (x.asHomogeneousIdeal.toIdeal : Set (Poly k)) from hx)
  obtain ⟨d,hd⟩ : ∃ d, (DirectSum.decompose (grading k) F d : Poly k) ∉
      x.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    exact hxF ((x.asHomogeneousIdeal.isHomogeneous.mem_iff (grading k)).mpr h)
  let A := DirectSum.decompose (grading k) F d
  have hA : (A : Poly k) ∈ I := (hI.mem_iff (grading k)).mp hF d
  have hz : ev x A ≠ 0 := mt (ev_zero x A).mp hd
  obtain ⟨G,hG,c,hc,hval⟩ := incidenceGeo_offIdealDirections (p := p) ((ev x).comp C)
    I hA (show (A : Poly k).IsHomogeneous d from A.property)
    (fun j => ev x (X j)) (by rw [ev_eval]; exact hz)
  let g : Fin 4 → P.WeightedForm := fun a => ⟨d, ⟨G a, (hG a).2⟩, (hG a).1⟩
  have he (a : Fin 4) : P.jetAt (g a) x = Pi.single a c := by
    funext l
    change ev x (pderiv l (G a)) = _
    rw [← ev_eval, hval, Pi.single_apply]
  have hlin : LinearIndependent (K x) (fun a => P.jetAt (g a) x) := by
    simp_rw [he]
    exact Pi.linearIndependent_single_of_ne_zero (v := fun _ => c) (fun _ => hc)
  exact ⟨g,(finrank_span_eq_card hlin).trans (Fintype.card_fin 4)⟩

#print axioms on_curve
#print axioms off_curve
end HartshorneC.Geo
