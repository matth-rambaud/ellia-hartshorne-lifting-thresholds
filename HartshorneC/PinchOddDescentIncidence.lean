module

public import HartshorneC.OddShearIncidence
public import StacksFrontier.AlgebraicGeometry.CurveFiniteMorphism.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial

namespace HartshorneC.OddGrid
private theorem dim_le_of_finite {X Y : Scheme} (f : X ⟶ Y) [IsFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y :=
  Topology.topologicalKrullDim_le_of_continuous_of_specializes_injective f.base f.continuous
    fun _ _ h he => eq_of_specializes_of_base_eq_of_isIntegralHom f h he

private theorem dim_affine_of_isAffine (X : Scheme) [IsAffine X] :
    topologicalKrullDim X = ringKrullDim Γ(X, ⊤) :=
  (IsHomeomorph.topologicalKrullDim_eq _ X.isoSpec.hom.homeomorph.isHomeomorph).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

/-- Over an affine one-dimensional base, a finite family of pairs with
two free shear parameters has dimension at most three. -/
theorem shearChart_dim {B U V : Scheme} [IsAffine B] [IsLocallyNoetherian B]
    (u : U ⟶ B) (v : V ⟶ B) [IsFinite u] [IsFinite v]
    (hB : topologicalKrullDim B ≤ 1) :
    topologicalKrullDim (AffineSpace (Fin 2) (pullback u v)) ≤ 3 := by
  let W := pullback u v
  let w : W ⟶ B := pullback.fst u v ≫ u
  have hw : IsFinite w := inferInstanceAs (IsFinite (pullback.fst u v ≫ u))
  have hA : IsAffine W := isAffine_of_isAffineHom w
  have hN : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian w
  have : IsNoetherianRing Γ(W, ⊤) := IsLocallyNoetherian.component_noetherian
    ⟨⊤, isAffineOpen_top W⟩
  have hW : topologicalKrullDim W ≤ (1 : WithBot ℕ∞) :=
    (dim_le_of_finite w).trans hB
  have hdim : ringKrullDim Γ(W, ⊤) ≤ (1 : WithBot ℕ∞) :=
    (dim_affine_of_isAffine W).symm.trans_le hW
  let e := AffineSpace.isoOfIsAffine (Fin 2) W
  calc topologicalKrullDim (AffineSpace (Fin 2) W) =
        ringKrullDim (MvPolynomial (Fin 2) Γ(W, ⊤)) :=
      (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    _ = ringKrullDim Γ(W, ⊤) + 2 := by rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]; simp
    _ ≤ 1 + 2 := add_le_add_left hdim (2 : WithBot ℕ∞)
    _ = 3 := by decide

/-- A morphism parametrizing possible shears on a chart gives a nonzero
polynomial containing the bad parameters on that chart. -/
theorem shearChart_incidence_polynomial
    {k : Type} [Field k] {B U V : Scheme} [IsAffine B]
    (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (u : U ⟶ B) (v : V ⟶ B) [IsFinite u] [IsFinite v]
    (hB : topologicalKrullDim B ≤ 1)
    (f : AffineSpace (Fin 2) (pullback u v) ⟶ AffineSpace (Fin 4) (Spec (.of k)))
    (hf : f ≫ (AffineSpace (Fin 4) (Spec (.of k)) ↘ Spec (.of k)) =
      (AffineSpace (Fin 2) (pullback u v) ↘ pullback u v) ≫ pullback.fst u v ≫ u ≫ b)
    (bad : (Fin 4 → k) → Prop)
    (hbad : ∀ x, bad x →
      gridPoint x ∈ Set.range (f ≫ (AffineSpace.SpecIso (Fin 4) (.of k)).hom).base) :
    ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧ ∀ x, bad x → eval x Q = 0 := by
  let s := (AffineSpace (Fin 2) (pullback u v) ↘ pullback u v) ≫ pullback.fst u v ≫ u ≫ b
  have hb : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
  have hW : IsAffine (pullback u v) := isAffine_of_isAffineHom (pullback.fst u v ≫ u)
  have hs : LocallyOfFiniteType s := by dsimp [s]; infer_instance
  have hN : IsLocallyNoetherian (AffineSpace (Fin 2) (pullback u v)) :=
    LocallyOfFiniteType.isLocallyNoetherian s
  have hQ : IsAffine (AffineSpace (Fin 2) (pullback u v)) := inferInstance
  have hNoeth : IsNoetherian (AffineSpace (Fin 2) (pullback u v)) := ⟨⟩
  have hdim := (shearChart_dim u v hB).trans_lt (by decide : (3 : WithBot ℕ∞) < 4)
  obtain ⟨Q, hQ, hvan⟩ := incidence_of_dimension f s hf hdim
  exact ⟨Q, hQ, fun x hx => hvan x (hbad x hx)⟩

/-- Polynomials for the two standard projection charts give a polynomial
for their union by multiplication. -/
theorem shear_incidence_polynomial_of_two_charts {k : Type} [Field k]
    (bad bad₀ bad₁ : (Fin 4 → k) → Prop)
    (hcover : ∀ x, bad x → bad₀ x ∨ bad₁ x)
    (h₀ : ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧ ∀ x, bad₀ x → eval x Q = 0)
    (h₁ : ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧ ∀ x, bad₁ x → eval x Q = 0) :
    ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧ ∀ x, bad x → eval x Q = 0 := by
  obtain ⟨Q₀, h₀, hv₀⟩ := h₀
  obtain ⟨Q₁, h₁, hv₁⟩ := h₁
  refine ⟨Q₀ * Q₁, mul_ne_zero h₀ h₁, fun x hx => ?_⟩
  rcases hcover x hx with hx | hx
  · rw [map_mul, hv₀ x hx, zero_mul]
  · rw [map_mul, hv₁ x hx, mul_zero]

#print axioms shearChart_incidence_polynomial

end HartshorneC.OddGrid
