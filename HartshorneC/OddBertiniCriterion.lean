module

public import HartshorneC.DivisorOddBertiniSmooth
public import HartshorneC.SmoothDimension

/-! Bertini for a system immersive away from a finite set and an additional
open condition on the parameter. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem smooth_member_away (D : FamilyDivisors.{0,0}) [IsAlgClosed D.k]
    [SmoothOfRelativeDimension 2 D.toBase] [IsProper D.toBase]
    [NoetherianSpace D.universalDivisorScheme]
    [LocallyOfFinitePresentation D.universalFamilyMap]
    (hgen : D.Generates) (x : D.X)
    (Z : Set D.X) (hz : Z.Finite) (hzc : ∀ z ∈ Z, IsClosed ({z} : Set D.X))
    (hr : 3 ≤ Nat.card D.basisIndex)
    (hjet : ∀ z : D.X, IsClosed ({z} : Set D.X) → z ∉ Z → Function.Surjective (D.evalVector z))
    (V : D.parameterBase.Opens) (hv : (V : Set D.parameterBase).Nonempty) :
    ∃ c : Fin (Module.finrank D.k D.V) → D.k,
      (∀ q : Spec (.of D.k), D.parameterPoint c q ∈ V) ∧
      (∀ w : D.universalDivisorScheme, ∀ q : Spec (.of D.k),
        D.universalFamilyMap w = D.parameterPoint c q →
        D.parameterProjection (D.universalDivisor.subschemeι w) ∉ Z) ∧
      D.sectionOf (∑ i, c i • D.basis i) ≠ 0 ∧
      Smooth ((D.divisor (∑ i, c i • D.basis i)).subschemeι ≫ D.toBase) := by
  have : Smooth D.toBase := SmoothOfRelativeDimension.smooth 2 _
  have : Nonempty D.X := ⟨x⟩
  obtain ⟨U,hu,hsm,ha⟩ := exists_smooth_parameterOpen_avoiding_finite D hgen
    (n := 2) hr (smooth_dimension 2 D.toBase).le Z hz hzc
    (fun z hc hn => ⟨smooth_local_dimension 2 D.toBase z, hjet z hc hn⟩)
  have := D.irreducibleSpace_parameterBase
  have hinter : ((U ⊓ V : D.parameterBase.Opens) : Set D.parameterBase).Nonempty := by
    obtain ⟨y, -, hy⟩ := (IrreducibleSpace.isIrreducible_univ D.parameterBase).2
      (U : Set D.parameterBase) (V : Set D.parameterBase) U.isOpen V.isOpen
      (by simpa using hu) (by simpa using hv)
    exact ⟨y,hy⟩
  obtain ⟨c,hc,hne,hs⟩ := exists_smooth_member_in_parameterOpen D hgen x U (U ⊓ V) hu hinter hsm
  exact ⟨c,fun q => (hc q).2,fun w q he => ha w (by rw [he]; exact (hc q).1),hne,hs⟩

#print axioms smooth_member_away
end HartshorneC.OddSplit
