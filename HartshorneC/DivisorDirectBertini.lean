module

public import HartshorneC.DivisorDirect
public import HartshorneC.PinchCurveSurface

@[expose] public noncomputable section

open AlgebraicGeometry

namespace HartshorneC

variable {p d : ℕ} {k : Type} [Field k] [IsAlgClosed k] {ι : ZMod p →+* k}

/-- On an algebraically closed labelled surface, a single class with bundle
recovery yields a smooth embedded curve with recovery after every field extension. -/
theorem ArrangementSurface.hasRecoveringDivisor_of_fieldExtendedBundleRecovery
    {D : Configuration ι} {q : grading k d} (S : ArrangementSurface D q) (hd : 0 < d)
    (N : (projectiveHypersurface q).Modules) [Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) N]
    (hrec : FieldExtendedBundleRecovery D q N) : HasRecoveringDivisor D q := by
  obtain ⟨b, -, hb⟩ := S.eventually_exists_smooth_cartierCurve hd N
  exact S.hasRecoveringDivisor_of_eventualCartierCurves N hrec ⟨b, hb⟩

/-- For each prime it suffices to find one positive-degree labelled surface
over an algebraically closed field with an invertible class satisfying bundle
recovery after every field extension. -/
theorem conjectureC_of_fieldExtendedBundleRecovery
    (h : ∀ p : ℕ, p.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k p) (_ : IsAlgClosed k)
        (ι : ZMod p →+* k) (D : Configuration ι) (d : ℕ) (q : grading k d),
        0 < d ∧ ArrangementSurface D q ∧
          ∃ N : (projectiveHypersurface q).Modules,
            Stacks.Ample.IsInvertibleModule (projectiveHypersurface q) N ∧
            FieldExtendedBundleRecovery D q N) : ConjectureC := by
  intro p hp
  obtain ⟨k, hk, hchar, halg, ι, D, d, q, hd, S, N, hN, hrec⟩ := h p hp
  exact ⟨k, hk, hchar, badCurve_of_recoveringDivisor D q hp S.nonzero
    (S.hasRecoveringDivisor_of_fieldExtendedBundleRecovery hd N hrec)⟩

end HartshorneC
