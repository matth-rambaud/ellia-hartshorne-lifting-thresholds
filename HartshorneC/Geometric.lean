module

public import HartshorneC.Counterexample

/-! The proof supplies an algebraically closed ground field in every
characteristic and excludes lifts over arbitrary Noetherian local domains. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Divisors

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

theorem geometric_counterexample (p : ℕ) (hp : p.Prime) :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ IsAlgClosed k ∧ HasBadCurve k := by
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
  exact ⟨K, inferInstance, hK, inferInstance,
    badCurve_of_recoveringDivisor _ q hp hs.nonzero hc⟩

end HartshorneC
