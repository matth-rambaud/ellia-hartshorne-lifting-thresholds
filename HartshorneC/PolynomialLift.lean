module

public import HartshorneC.ProjectiveModel
public import HartshorneC.Ramification
public import HartshorneC.MarkedLines
public import HartshorneC.PinchTwistLift

/-! Transfer from the actual embedded lifting problem to polynomial projective
space at exactly the finite orders used in the two-divisor argument. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology

open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Move a specified special fibre square to polynomial projective space. -/
theorem polynomial_cartesian {R S : CommRingCat} {Y Z : Scheme} {u : Z ⟶ Y}
    {i : Y ⟶ P3 R} {i₀ : Z ⟶ P3 S} {f : R ⟶ S} (h : IsPullback u i₀ i (ambientMap f)) :
    IsPullback u (i₀ ≫ (projectiveModelIso S).hom) (i ≫ (projectiveModelIso R).hom)
      (projModelMap 3 f.hom) :=
  h.paste_vert (IsPullback.of_vert_isIso ⟨projectiveModelIso_hom_naturality f⟩)

/-- The input for recovering a line configuration. The closed immersion
on the residue field is obtained by the indicated base change of i. -/
def RecoversLines {p : ℕ} {k : Type} [Field k] {C : Scheme} {ι : ZMod p →+* k}
    (i : C ⟶ polynomialP3 (.of k)) (D : Configuration ι) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K)
    (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    (red : R →+* K), Function.Surjective red →
    ∀ (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ (hπ : red π = 0)
    (Z X : Scheme) (i₀ : Z ⟶ polynomialP3 (.of K))
    (j : X ⟶ polynomialP3 (.of (Trunc π (2*e+1)))) (v : Z ⟶ C) (u : Z ⟶ X),
    IsClosedImmersion i₀ → IsClosedImmersion j →
    Flat (j ≫ projModelToSpec (Trunc π (2*e+1)) 3) →
    IsPullback v i₀ i (projModelMap 3 f) →
    IsPullback u i₀ j (projModelMap 3 (truncRed red hπ (Nat.succ_pos (2*e)))) →
    Nonempty (D.MarkedLines f (truncRed red hπ (Nat.succ_pos e)))

/-- Recovering the marked grid suffices to rule out arbitrary ramification. -/
theorem RecoversLines.noCharZeroLift {k : Type} [Field k] {C : Scheme}
    {p : ℕ} [CharP k p] (hp : p.Prime)
    {i : C ⟶ polynomialP3 (.of k)} [IsClosedImmersion i]
    {ι : ZMod p →+* k} {D : Configuration ι} (h : RecoversLines i D) :
    NoCharZeroLift (i ≫ (projectiveModelIso (.of k)).inv) := by
  apply noCharZeroLift_of_finite_order hp
  intro K _ f R _ _ _ _ red hs π e hi he hπ hL
  let I := i ≫ (projectiveModelIso (.of k)).inv
  let f' := CommRingCat.ofHom f
  let A := CommRingCat.of (Trunc π (2*e+1))
  let s := CommRingCat.ofHom (truncRed red hπ (Nat.succ_pos (2*e)))
  let i₀ := extended I f' ≫ (projectiveModelIso (.of K)).hom
  have h₀ : IsPullback (pullback.fst I (ambientMap f')) i₀ i (projModelMap 3 f) := by
    have hc := polynomial_cartesian (IsPullback.of_hasPullback I (ambientMap f'))
    simpa only [i₀, extended, I, f', CommRingCat.hom_ofHom, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hc
  obtain ⟨X, j, u, hj, hjflat, hcart⟩ := hL
  have hj' : Flat ((j ≫ (projectiveModelIso A).hom) ≫ projModelToSpec A 3) := by
    rw [Category.assoc, projectiveModelIso_hom_structure]
    exact hjflat
  obtain ⟨G⟩ := h K f R red hs π e hi he hπ _ X i₀ (j ≫ (projectiveModelIso A).hom) _ u
    (by unfold i₀ extended I; infer_instance) (by infer_instance) hj' h₀
    (polynomial_cartesian (f := s) hcart)
  exact D.markedLines_force_characteristic f hs hi hπ _ G

/-- The remaining existence problem in the polynomial model. -/
def GridCurveExists (p : ℕ) : Prop :=
  ∃ (k : Type) (_ : Field k), CharP k p ∧
    ∃ (C : Scheme) (i : C ⟶ polynomialP3 (.of k)),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3) ∧
      GeometricallyIntegral (i ≫ projModelToSpec k 3) ∧
      ∃ (ι : ZMod p →+* k) (D : Configuration ι), RecoversLines i D

theorem conjectureC_of_gridCurves (h : ∀ p : ℕ, p.Prime → GridCurveExists p) :
    ConjectureC := by
  intro p hp
  obtain ⟨k, _, hk, C, i, hC, hi, hs, hg, ι, D, hr⟩ := h p hp
  refine ⟨k, inferInstance, hk, C, i ≫ (projectiveModelIso (.of k)).inv, hC,
    inferInstance, ?_, ?_, hr.noCharZeroLift hp⟩
  · rw [Category.assoc, projectiveModelIso_inv_structure]
    exact hs
  · rw [Category.assoc, projectiveModelIso_inv_structure]
    exact hg

end HartshorneC
