module

public import HartshorneC.PinchExtendTwist
public import HartshorneC.DivisorDirectBertini

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Extending an arrangement twice gives the arrangement over the composed
coefficient homomorphism, with all labels unchanged. -/
theorem Configuration.baseExtend_comp {p : ℕ} {k K L : Type} [Field k] [Field K] [Field L]
    {c : ZMod p →+* k} (D : Configuration c) (f : k →+* K) (η : K →+* L) :
    (D.baseExtend f).baseExtend η = D.baseExtend (η.comp f) := by
  rfl

/-- A property of labelled surfaces over fields, including any geometric
or cohomological conditions needed for recovery. -/
abbrev LabelledSurfacePredicate : Type 1 :=
  ∀ {p d : ℕ} [NeZero p] {k : Type} [Field k] {c : ZMod p →+* k}
    {D : Configuration c} {q : grading k d}, LabelledSurface D q → Prop

/-- For a fixed starting arrangement, all labelled surfaces of sufficiently
high degree satisfy the property over every extension of the starting field. -/
def EventuallyGoodLabelledSurfaces (G : LabelledSurfacePredicate) : Prop :=
  ∀ (p : ℕ) (hp : p.Prime),
    letI : Fact p.Prime := ⟨hp⟩
    let k := AlgebraicClosure (ZMod p)
    ∀ D : Configuration (ZMod.castHom (dvd_refl p) k),
      ∃ n : ℕ, ∀ (K : Type) [Field K] (f : k →+* K) (d : ℕ) (_ : n ≤ d)
        (q : grading K d) (F : LabelledSurface (D.baseExtend f) q), G F

/-- The property holds on the transported labelled surface in every model
of every extension of its coefficient field. -/
def LabelledSurface.GoodOnFieldExtensions (G : LabelledSurfacePredicate)
    {p d : ℕ} [NeZero p] {k : Type} [Field k] {c : ZMod p →+* k}
    {D : Configuration c} {q : grading k d} (F : LabelledSurface D q) : Prop :=
  ∀ (K : Type) [Field K] (η : k →+* K) (a : grading K d)
    (g : projectiveHypersurface a ⟶ projectiveHypersurface q)
    (h : IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed η))
    (ha : (a : Poly K) ≠ 0), G (F.baseExtend η h ha)

/-- The difference twist of two effective Cartier divisors is invertible. -/
theorem isInvertibleModule_differenceTwist {X : Scheme} (I J : X.IdealSheafData)
    (hI : IsEffectiveCartierDivisor I) (hJ : IsEffectiveCartierDivisor J) :
    Stacks.Ample.IsInvertibleModule X (differenceTwist I J) := by
  have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (invertibleSheaf I) :=
    isInvertible_invertibleSheaf I
  have : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (invertibleSheaf I) :=
    Stacks.InvertibleBridge.stacksIsInvertible_of_algebraicGeometryIsInvertible
  have := stacksIsInvertible_negativeTwist J
  exact Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
    (Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ (invertibleSheaf I) (negativeTwist J))

/-- Uniform good geometry on high-degree surfaces, together with bundle
recovery from that geometry after field extension, implies Conjecture C. -/
theorem conjectureC_of_eventually_good (G : LabelledSurfacePredicate)
    (eventual : EventuallyGoodLabelledSurfaces G)
    (recover : ∀ {p d : ℕ} [NeZero p] {k : Type} [Field k] {c : ZMod p →+* k}
      {D : Configuration c} {q : grading k d} (F : LabelledSurface D q),
      F.GoodOnFieldExtensions G →
        FieldExtendedBundleRecovery D q (differenceTwist F.leftIdeal F.rightIdeal)) :
    ConjectureC := by
  apply conjectureC_of_fieldExtendedBundleRecovery
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨D⟩ := exists_configuration (k := k) (p := p)
  obtain ⟨n, hn⟩ := eventual p hp D
  let d := n + Fintype.card (Configuration.LineLabel p)
  obtain ⟨m, q, hs⟩ := D.exists_arrangement_surface d (by unfold d; omega)
  let K := GenericCoefficientField k (Fin m)
  let f := algebraMap k K
  have hK : CharP K p := charP_of_injective_ringHom f.injective p
  obtain ⟨F⟩ := hs.labelled
  have hd : n ≤ d+1 := by unfold d; omega
  have hgood : F.GoodOnFieldExtensions G := by
    intro L _ η a g h ha
    have H := hn L (η.comp f) (d+1) hd a
    rw [← D.baseExtend_comp f η] at H
    exact H (F.baseExtend η h ha)
  exact ⟨K, inferInstance, hK, inferInstance, _, _, d+1, q, Nat.succ_pos d, hs,
    differenceTwist F.leftIdeal F.rightIdeal,
    isInvertibleModule_differenceTwist _ _ F.leftIdeal_cartier F.rightIdeal_cartier,
    recover F hgood⟩

#print axioms conjectureC_of_eventually_good

end HartshorneC
