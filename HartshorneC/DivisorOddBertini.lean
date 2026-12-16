module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFlatOpenJacobian
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Bertini Stacks.LinearSubspace

namespace HartshorneC

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Smoothness for a general member from surjective jet matrices outside a forbidden
set. Over the forbidden set the universal divisor on the chosen parameter open has
no closed points in the corresponding fibres. -/
theorem exists_smooth_parameterOpen_of_evalMatrix_away
    (D : FamilyDivisors.{u, u}) [IsAlgClosed D.k] [Smooth D.toBase]
    [LocallyOfFiniteType D.toBase] [NoetherianSpace D.universalDivisorScheme]
    (W : D.parameterBase.Opens) (hW : (W : Set D.parameterBase).Nonempty)
    {n : ℕ} (hnr : n + 1 ≤ Nat.card D.basisIndex)
    (hX : topologicalKrullDim D.X ≤ (n : WithBot ℕ∞)) (Z : Set D.X)
    (havoid : ∀ (x : D.X), IsClosed ({x} : Set D.X) → x ∈ Z →
      ∀ w : (D.universalDivisorSchemeOver W).toScheme,
        IsClosed ({w} : Set (D.universalDivisorSchemeOver W).toScheme) →
        D.parameterProjection.base (D.universalDivisor.subschemeι.base
          ((D.universalDivisorSchemeOver W).ι.base w)) ≠ x)
    (hjet : ∀ (x : D.X), IsClosed ({x} : Set D.X) → x ∉ Z →
      ∃ M : D.basisIndex → Fin (n + 1) → D.k,
        Function.Surjective (coeffMap M) ∧
        ∀ w : (D.universalDivisorSchemeOver W).toScheme,
          IsClosed ({w} : Set (D.universalDivisorSchemeOver W).toScheme) →
          D.parameterProjection.base (D.universalDivisor.subschemeι.base
            ((D.universalDivisorSchemeOver W).ι.base w)) = x →
          (∃ j, D.universalDivisor.subschemeι.base
            ((D.universalDivisorSchemeOver W).ι.base w) ∈
              D.parameterSpace.basicOpen (D.evalCoordForm M j)) →
          w ∈ (D.universalFamilyMapOver W).smoothLocus) :
    ∃ U : D.parameterBase.Opens, (U : Set D.parameterBase).Nonempty ∧
      ((D.universalFamilyMap ⁻¹ᵁ U : D.universalDivisorScheme.Opens) :
        Set D.universalDivisorScheme) ⊆
        (D.universalFamilyMap.smoothLocus : Set D.universalDivisorScheme) := by
  classical
  refine D.exists_nonempty_opens_subset_smoothLocus_of_fiber_le_over W hW hnr hX
    (D.fiber_nonSmoothToXOver_le_of_isClosed_singleton W fun x hx => ?_)
  by_cases hz : x ∈ Z
  · refine D.topologicalKrullDim_fiber_nonSmoothToXOver_le_of_closedPoints W hx ∅
      isClosed_empty (fun w hw _ hwx => (havoid x hx hz w hw hwx).elim) ?_
    have : IsEmpty (↑(∅ : Set (D.universalDivisorSchemeOver W).toScheme)) := inferInstance
    have : IsEmpty (IrreducibleCloseds (↑(∅ : Set (D.universalDivisorSchemeOver W).toScheme))) :=
      ⟨fun T => T.isIrreducible.nonempty.elim fun x _ => isEmptyElim x⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le
  · obtain ⟨M, hM, hsm⟩ := hjet x hx hz
    simpa only [Fintype.card_fin] using
      D.topologicalKrullDim_fiber_nonSmoothToXOver_le_of_evalSubspace W hx M hM hsm


/-- A nonempty additional open condition can be imposed on a smooth member of the
linear system. The chosen rational parameter and its membership are retained. -/
theorem exists_smooth_member_in_parameterOpen
    (D : FamilyDivisors.{u, u}) [IsAlgClosed D.k] [Smooth D.toBase]
    [LocallyOfFinitePresentation D.universalFamilyMap]
    (hgen : D.Generates) (x : D.X)
    (U W : D.parameterBase.Opens)
    (hU : (U : Set D.parameterBase).Nonempty) (hW : (W : Set D.parameterBase).Nonempty)
    (hsm : ((D.universalFamilyMap ⁻¹ᵁ U : D.universalDivisorScheme.Opens) :
        Set D.universalDivisorScheme) ⊆
        (D.universalFamilyMap.smoothLocus : Set D.universalDivisorScheme)) :
    ∃ c : Fin (Module.finrank D.k D.V) → D.k,
      (∀ q : Spec (.of D.k), D.parameterPoint c q ∈ W) ∧
      D.sectionOf (∑ i, c i • D.basis i) ≠ 0 ∧
      Smooth ((D.divisor (∑ i, c i • D.basis i)).subschemeι ≫ D.toBase) := by
  have := D.irreducibleSpace_parameterBase
  have hinter : ((U ⊓ W : D.parameterBase.Opens) : Set D.parameterBase).Nonempty := by
    obtain ⟨y, -, hy⟩ := (IrreducibleSpace.isIrreducible_univ D.parameterBase).2
      (U : Set D.parameterBase) (W : Set D.parameterBase) U.isOpen W.isOpen
      (let ⟨y, hy⟩ := hU; ⟨y, trivial, hy⟩) (let ⟨y, hy⟩ := hW; ⟨y, trivial, hy⟩)
    exact ⟨y, hy⟩
  obtain ⟨c, hc, hne⟩ := D.exists_mem_and_sectionOf_ne_zero hgen x (U ⊓ W) hinter
  have hspecial : Smooth ((D.specializedDivisor D.k c).subschemeι ≫ D.baseChangeToSpec D.k) := by
    rw [D.specializedDivisor_eq_comap D.k c]
    exact smooth_of_isPullback_of_subset_smoothLocus D.universalFamilyMap U hsm
      (D.parameterPoint c) (fun q => (hc q).1) (D.specializedToUniversal D.k c) _
      (D.isPullback_universalFamilyMap D.k c)
  exact ⟨c, fun q => (hc q).2, hne, D.smooth_divisor_of_smooth_specializedDivisor c hspecial⟩

/-- A parameter open avoiding an incidence scheme whose closed-point fibre dimension
plus the corresponding incidence-base dimension is smaller than the parameter dimension.
For identified pairs on a surface, the two independent value conditions are used to
bound the fibre dimension over the at-most-one-dimensional pair scheme. -/
theorem exists_parameterOpen_avoiding_incidence
    (D : FamilyDivisors.{u, u}) {A P : Scheme.{u}}
    (a : A ⟶ Spec (.of D.k)) [LocallyOfFiniteType a] [NoetherianSpace A]
    (p : P ⟶ Spec (.of D.k)) [LocallyOfFiniteType p]
    (f : A ⟶ P) (hf : f ≫ p = a)
    (g : A ⟶ D.parameterBase) (hg : g ≫ (D.parameterBase ↘ Spec (.of D.k)) = a)
    {d : WithBot ℕ∞} (hd : d < (Nat.card D.basisIndex : WithBot ℕ∞))
    (hfib : ∀ x : A, IsClosed ({x} : Set A) →
      topologicalKrullDim (f.fiber (f x)) + topologicalKrullDimAt P (f x) ≤ d) :
    ∃ U : D.parameterBase.Opens, (U : Set D.parameterBase).Nonempty ∧
      ∀ x : A, g x ∉ U := by
  have hdim := topologicalKrullDim_le_of_isClosed_singleton_fiber_add_target D.k a p f hf
    (fun x hx => (add_le_add (topologicalKrullDimAt_le_topologicalKrullDim (f.asFiber x))
      le_rfl).trans (hfib x hx))
  have hne := AffineSpace.closure_range_ne_univ_of_topologicalKrullDim_lt
    D.k D.basisIndex g a hg (hdim.trans_lt hd)
  exact ⟨⟨(closure (Set.range g.base))ᶜ, isClosed_closure.isOpen_compl⟩,
    Set.nonempty_compl.mpr hne, fun x h => h (subset_closure ⟨x, rfl⟩)⟩

#print axioms exists_parameterOpen_avoiding_incidence
#print axioms exists_smooth_parameterOpen_of_evalMatrix_away
#print axioms exists_smooth_member_in_parameterOpen

end HartshorneC
