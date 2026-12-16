module

public import HartshorneC.PinchOddDescentIncidence
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial

namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false

/-- Eliminate a common projection coordinate from two chart shear equations.
The first and third parameters are solved for, while the other two are free.
The same statement applies on the other chart after permuting the parameters. -/
theorem shear_equations_incidence_polynomial
    (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (hdim : ringKrullDim A ≤ 1) (u d₀ d₁ : A) (σ : Equiv.Perm (Fin 4)) :
    ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧
      ∀ x : Fin 4 → k, (∃ q : A →ₐ[k] k,
        x (σ 0) + q u * x (σ 1) = q d₀ ∧ x (σ 2) + q u * x (σ 3) = q d₁) →
          eval x Q = 0 := by
  let R := MvPolynomial (Fin 2) A
  let params : Fin 4 → R := fun a =>
    (![C d₀ - C u * X 0, X 0, C d₁ - C u * X 1, X 1] : Fin 4 → R) (σ.symm a)
  let ψ : MvPolynomial (Fin 4) k →ₐ[k] R := aeval params
  let S : Scheme := Spec (.of R)
  let D := AffineSpace (Fin 4) (Spec (.of k))
  let e := AffineSpace.SpecIso (Fin 4) (.of k)
  let f : S ⟶ D := Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ e.inv
  let s : S ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have hs : LocallyOfFiniteType s := by
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 (Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A)
        (inferInstance : Algebra.FiniteType A R)))
  have hN : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hS : NoetherianSpace S := inferInstanceAs (NoetherianSpace (Spec (.of R)))
  have hb : f ≫ (D ↘ Spec (.of k)) = s := by
    rw [show f = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ e.inv from rfl, Category.assoc]
    rw [AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun z => ψ.commutes z)
  have hdimS : topologicalKrullDim S < (4 : WithBot ℕ∞) := by
    change topologicalKrullDim (PrimeSpectrum R) < _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing]
    rw [ENat.card_eq_coe_natCard, Nat.card_fin]
    change ringKrullDim A + 2 < 4
    have h : ringKrullDim A + 2 ≤ 1 + (2 : WithBot ℕ∞) := add_le_add_left hdim 2
    exact h.trans_lt (by decide : (1 : WithBot ℕ∞) + 2 < 4)
  obtain ⟨Q, hQ, hvan⟩ := incidence_of_dimension f s hb hdimS
  refine ⟨Q, hQ, fun x ⟨q, h₀, h₁⟩ => hvan x ?_⟩
  let ev : R →+* k := eval₂Hom q.toRingHom ![x (σ 1), x (σ 3)]
  have he : ev.comp ψ.toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev, ψ, R]
    · intro a
      change ev (aeval params (X a)) = eval x (X a)
      rw [aeval_X, eval_X]
      obtain ⟨b, rfl⟩ := σ.surjective a
      change ev (params (σ b)) = x (σ b)
      simp only [params, Equiv.symm_apply_apply]
      fin_cases b <;> simp [ev, R, ← h₀, ← h₁]
  let z : S := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  refine ⟨z, ?_⟩
  change (f ≫ e.hom) z = gridPoint x
  rw [show f ≫ e.hom = Spec.map (CommRingCat.ofHom ψ.toRingHom) by simp [f]]
  apply PrimeSpectrum.ext
  exact congrArg RingHom.ker he

#print axioms shear_equations_incidence_polynomial

end HartshorneC.OddGrid
