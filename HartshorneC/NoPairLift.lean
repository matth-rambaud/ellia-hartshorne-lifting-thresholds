module

public import HartshorneC.PinchLineSpecialUnion
public import HartshorneC.IncidenceBertiniIntersectionDivisors

/-! No simultaneous relative Cartier lift beyond the ramification index. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC.LabelledSurface

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)

abbrev leftIdeal :=
  productLineIdeal fun a : Option (PrimePoint p) => F.line (.inl a)

abbrev rightIdeal :=
  productLineIdeal fun b : Bool ⊕ PrimeLine p => F.line (.inr b)

/-- A scheme version of the obstruction. The divisors on the special
surface are the actual finite products of the line ideals. The lift
need not come with any chosen sections, labels or component splittings. -/
theorem no_pair_lift {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {e n : ℕ} (he : Associated (p : R) (π^e))
    (hn : e < n) {ρ : R →+* k} (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {S : Scheme} (g : S ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion g]
    (s : projectiveHypersurface q ⟶ S)
    (hc : IsPullback s (projectiveHypersurfaceι q) g
      (modRed (truncRed ρ hr (Nat.zero_lt_of_lt hn)))) :
    ¬ ∃ I J : S.IdealSheafData,
      IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) I ∧
      IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) J ∧
      I.comap s = F.leftIdeal ∧ J.comap s = F.rightIdeal := by
  rintro ⟨I, J, hI, hJ, hi, hj⟩
  have hc' := D.characteristic_of_relative_divisors (RingHom.id k)
    hπ (Nat.zero_lt_of_lt hn) hρ hr g _ s hc F.leftIdeal F.rightIdeal
      F.leftLineComponents F.rightLineComponents I J hI hJ hi hj
  exact hn.not_ge ((trunc_char_iff hπ he n).mp hc')

end HartshorneC.LabelledSurface
