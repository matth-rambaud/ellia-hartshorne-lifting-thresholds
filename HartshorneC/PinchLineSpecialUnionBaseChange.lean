module

public import HartshorneC.PinchLineSpecialUnion

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective parametrization of a line commutes with changing the
coefficient ring. -/
theorem LineFrame.UnitMinor.embedding_baseChange_commutes {A K : Type} [CommRing A] [CommRing K]
    (η : A →+* K) {L : LineFrame A} (P : L.UnitMinor) (Q : (L.map η).UnitMinor) :
    projModelMap 1 η ≫ P.embedding = Q.embedding ≫ modRed η := by
  have h : (polyGradedMap (Fin 2) η).comp L.lineGradedMap =
      (L.map η).lineGradedMap.comp (polyGradedMap (Fin 4) η) := by
    apply GradedRingHom.ext
    have he : (MvPolynomial.map η).comp L.lineGradedMap.toRingHom =
        (L.map η).lineGradedMap.toRingHom.comp (MvPolynomial.map η) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [RingHom.comp_apply]
      · intro a
        simp [RingHom.comp_apply, LineFrame.coordImage, LineFrame.map]
    intro q
    exact DFunLike.congr_fun he q
  exact (Proj.map_comp L.lineGradedMap (polyGradedMap (Fin 2) η) _ _).symm.trans
    ((Proj_map_congr _ _ _ _ h).trans (Proj.map_comp (polyGradedMap (Fin 4) η)
      (L.map η).lineGradedMap _ _))

/-- The change-of-coefficients square of the line’s projective closed
immersion is Cartesian. -/
theorem LineFrame.UnitMinor.embedding_baseChange_cartesian {A K : Type} [CommRing A] [CommRing K]
    (η : A →+* K) {L : LineFrame A} (P : L.UnitMinor) (Q : (L.map η).UnitMinor) :
    IsPullback (projModelMap 1 η) Q.embedding P.embedding (modRed η) := by
  have h : IsPullback (projModelMap 1 η) (Q.embedding ≫ projModelToSpec K 3)
      (P.embedding ≫ projModelToSpec A 3) (Spec.map (CommRingCat.ofHom η)) := by
    rw [Q.embedding_structure, P.embedding_structure]
    exact (isPullback_projModelToSpec A K 1 η).flip
  exact h.of_bot (P.embedding_baseChange_commutes η Q) (isPullback_projModelToSpec A K 3 η).flip

#print axioms LineFrame.UnitMinor.embedding_baseChange_cartesian

/-- In a Cartesian coefficient change of an ambient subscheme, the
product ideal of a disjoint family has the mapped projective lines as
its clopen components. -/
def LineComponents.of_projective_baseChange {k K J : Type} [Field k] [Field K] [Fintype J]
    (η : k →+* K) {S T : Scheme} {g : S ⟶ polynomialP3 (.of k)}
    {g₀ : T ⟶ polynomialP3 (.of K)} [IsClosedImmersion g₀] {u : T ⟶ S}
    (h : IsPullback u g₀ g (modRed η)) {L : J → LineFrame k}
    (P : ∀ a, (L a).UnitMinor) (Q : ∀ a, ((L a).map η).UnitMinor)
    (f : ∀ _a : J, polynomialP1 (.of k) ⟶ S) [∀ a, IsClosedImmersion (f a)]
    (hf : ∀ a, f a ≫ g = (P a).embedding)
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) :
    LineComponents g₀ ((productLineIdeal f).comap u) Q := by
  have hw (a : J) : (projModelMap 1 η ≫ f a) ≫ g = (Q a).embedding ≫ modRed η := by
    rw [Category.assoc, hf, (P a).embedding_baseChange_commutes η (Q a)]
  let e (a : J) := h.lift (projModelMap 1 η ≫ f a) (Q a).embedding (hw a)
  have hleft (a : J) : e a ≫ u = projModelMap 1 η ≫ f a := h.lift_fst _ _ _
  have hright (a : J) : e a ≫ g₀ = (Q a).embedding := h.lift_snd _ _ _
  letI (a : J) : IsClosedImmersion (e a) := by
    have : IsClosedImmersion (e a ≫ g₀) := by
      rw [hright]
      infer_instance
    exact IsClosedImmersion.of_comp _ g₀
  have hline (a : J) : IsPullback (e a) (projModelMap 1 η) u (f a) := by
    have ha := (P a).embedding_baseChange_cartesian η (Q a)
    rw [← hright, ← hf] at ha
    exact (ha.of_bot (hleft a).symm h).flip
  exact LineComponents.of_product_baseChange g₀ Q u f e (fun _ => projModelMap 1 η)
    hline hright hd

#print axioms LineComponents.of_projective_baseChange

namespace LabelledSurface

variable {p d : ℕ} {k K : Type} [Field k] [Field K]
  {c : ZMod p →+* k} {D : Configuration c} {q : grading k d} (F : LabelledSurface D q)
  (η : k →+* K) {T : Scheme} {g₀ : T ⟶ polynomialP3 (.of K)} [IsClosedImmersion g₀]
  {u : T ⟶ projectiveHypersurface q} (h : IsPullback u g₀ (projectiveHypersurfaceι q) (modRed η))

/-- The left labelled components of the base-changed special divisor. -/
def leftLineComponents_baseChange [Fintype (Option (PrimePoint p))] :
    LineComponents g₀
      ((productLineIdeal fun a : Option (PrimePoint p) => F.line (.inl a)).comap u)
      (D.leftUnitMinor η) := by
  letI (a : Option (PrimePoint p)) : IsClosedImmersion (F.line (.inl a)) := F.closed (.inl a)
  exact LineComponents.of_projective_baseChange η h (D.leftUnitMinor (RingHom.id k))
    (D.leftUnitMinor η) _ (fun a => F.hom (.inl a)) F.leftDisjoint

/-- The right labelled components of the base-changed special divisor. -/
def rightLineComponents_baseChange [Fintype (Bool ⊕ PrimeLine p)] :
    LineComponents g₀
      ((productLineIdeal fun b : Bool ⊕ PrimeLine p => F.line (.inr b)).comap u)
      (D.rightUnitMinor η) := by
  letI (b : Bool ⊕ PrimeLine p) : IsClosedImmersion (F.line (.inr b)) := F.closed (.inr b)
  exact LineComponents.of_projective_baseChange η h (D.rightUnitMinor (RingHom.id k))
    (D.rightUnitMinor η) _ (fun b => F.hom (.inr b)) F.rightDisjoint

#print axioms leftLineComponents_baseChange
#print axioms rightLineComponents_baseChange

include η h

/-- Relative Cartier lifts of the two base-changed products force the
characteristic to vanish in the truncation. -/
theorem characteristic_of_relativeCartier_products
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype (Option (PrimePoint p))] [Fintype (Bool ⊕ PrimeLine p)]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {S : Scheme} (g : S ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion g]
    (v : T ⟶ S) (hv : IsPullback v g₀ g (modRed (truncRed ρ hr hn)))
    (I J : S.IdealSheafData)
    (hI : Stacks.Divisors.IsRelativeEffectiveCartierDivisor
      (g ≫ projModelToSpec (Trunc π n) 3) I)
    (hJ : Stacks.Divisors.IsRelativeEffectiveCartierDivisor
      (g ≫ projModelToSpec (Trunc π n) 3) J)
    (hi : I.comap v = (productLineIdeal fun a : Option (PrimePoint p) => F.line (.inl a)).comap u)
    (hj : J.comap v = (productLineIdeal fun b : Bool ⊕ PrimeLine p => F.line (.inr b)).comap u) :
    (p : Trunc π n) = 0 :=
  D.characteristic_of_relative_divisors η hπ hn hρ hr g g₀ v hv _ _
    (F.leftLineComponents_baseChange η h) (F.rightLineComponents_baseChange η h) I J hI hJ hi hj

#print axioms characteristic_of_relativeCartier_products

end LabelledSurface

end HartshorneC
