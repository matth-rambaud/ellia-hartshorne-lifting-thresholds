module

public import HartshorneC.Geometric

/-! The explicit finite-order obstruction for the same construction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Divisors
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For e the valuation of p, a flat embedded lift already fails at length 2e+1. -/
def NoTwiceOrderLift (p : ℕ) {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K)
    (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    (red : R →+* K), Function.Surjective red →
    ∀ (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ (hπ : red π = 0),
      Associated (p : R) (π ^ e) →
      ¬ HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
        (CommRingCat.ofHom (truncRed red hπ (Nat.succ_pos (2 * e))))

theorem RecoversLines.noTwiceOrderLift {k : Type} [Field k] {C : Scheme}
    {p : ℕ}
    {i : C ⟶ polynomialP3 (.of k)} [IsClosedImmersion i]
    {ι : ZMod p →+* k} {D : Configuration ι} (h : RecoversLines i D) :
    NoTwiceOrderLift p (i ≫ (projectiveModelIso (.of k)).inv) := by
  intro K _ f R _ _ _ _ red hs π e hi he hπ hpe hL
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
  have hz : (p : Trunc π (e + 1)) = 0 := D.markedLines_force_characteristic f hs hi hπ _ G
  exact Nat.not_succ_le_self e ((trunc_char_iff hi hpe (e + 1)).mp hz)

/-- One curve in each characteristic, for all residue extensions and all e. -/
theorem finite_order_counterexample (p : ℕ) (hp : p.Prime) :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ IsAlgClosed k ∧
      ∃ (C : Scheme) (i : C ⟶ P3 (.of k)),
        Nonempty C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of k)) ∧
        GeometricallyIntegral (i ≫ structureMap (.of k)) ∧
        NoTwiceOrderLift p i ∧ NoCharZeroLift i := by
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨D⟩ := exists_configuration (k := k) (p := p)
  obtain ⟨n, hn⟩ := eventually_good p hp D
  let d := n + Fintype.card (Configuration.LineLabel p)
  obtain ⟨m, q, hs⟩ := D.exists_arrangement_surface d (by unfold d; omega)
  let K := GenericCoefficientField k (Fin m)
  let f := algebraMap k K
  have hK : CharP K p := charP_of_injective_ringHom f.injective p
  obtain ⟨F⟩ := hs.labelled
  have hd : n ≤ d+1 := by unfold d; omega
  have hgood : F.GoodOnFieldExtensions LabelledSurface.Good := by
    intro L _ η a g h ha
    have H := hn L (η.comp f) (d+1) hd a
    rw [← D.baseExtend_comp f η] at H
    exact H (F.baseExtend η h ha)
  let N : (projectiveHypersurface q).Modules := differenceTwist F.leftIdeal F.rightIdeal
  have : Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) N :=
    isInvertibleModule_differenceTwist _ _ F.leftIdeal_cartier F.rightIdeal_cartier
  have hc := hs.hasRecoveringDivisor_of_fieldExtendedBundleRecovery (Nat.succ_pos d) N
    (F.fieldExtended_of_good hgood)
  obtain ⟨C, i, hC, hi, hsm, hg, hr⟩ := hc
  have recover := recoversLines_of_cartierCurveData (D.baseExtend f) i q hs.nonzero hr
  refine ⟨K, inferInstance, hK, inferInstance, C, i ≫ (projectiveModelIso (.of K)).inv,
    hC, inferInstance, ?_, ?_, recover.noTwiceOrderLift, recover.noCharZeroLift hp⟩
  · rw [Category.assoc, projectiveModelIso_inv_structure]
    exact hsm
  · rw [Category.assoc, projectiveModelIso_inv_structure]
    exact hg

#print axioms finite_order_counterexample

end HartshorneC
