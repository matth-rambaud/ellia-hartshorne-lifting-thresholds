module

public import HartshorneC.OddShearOrbit
public import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension

/-! Extract incidence polynomials from lower-dimensional parameter spaces. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
namespace HartshorneC.OddGrid

variable {k : Type} [Field k] {d : ℕ}

def gridPoint (x : Fin d → k) : PrimeSpectrum (MvPolynomial (Fin d) k) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

theorem incidence_polynomial (T : Set (PrimeSpectrum (MvPolynomial (Fin d) k)))
    (h : closure T ≠ Set.univ) :
    ∃ P : MvPolynomial (Fin d) k, P ≠ 0 ∧ ∀ x : Fin d → k, gridPoint x ∈ T → eval x P = 0 := by
  have hn : PrimeSpectrum.vanishingIdeal T ≠ ⊥ := by
    intro he
    apply h
    rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, he, PrimeSpectrum.zeroLocus_bot]
  obtain ⟨P,hP,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨P,hne,fun x hx => (PrimeSpectrum.mem_vanishingIdeal _ _).mp hP (gridPoint x) hx⟩

theorem incidence_of_dimension {A : Scheme} (f : A ⟶ AffineSpace (Fin d) (Spec (.of k)))
    (s : A ⟶ Spec (.of k)) [LocallyOfFiniteType s] [NoetherianSpace A]
    (hf : f ≫ (AffineSpace (Fin d) (Spec (.of k)) ↘ Spec (.of k)) = s)
    (hd : topologicalKrullDim A < (d : WithBot ℕ∞)) :
    ∃ P : MvPolynomial (Fin d) k, P ≠ 0 ∧ ∀ x : Fin d → k,
      gridPoint x ∈ Set.range (f ≫ (AffineSpace.SpecIso (Fin d) (.of k)).hom).base → eval x P = 0 := by
  apply incidence_polynomial
  have h := AffineSpace.closure_range_ne_univ_of_topologicalKrullDim_lt k (Fin d) f s hf
    (by simpa using hd)
  let e := (AffineSpace.SpecIso (Fin d) (.of k)).hom.homeomorph
  change closure (Set.range (e ∘ f.base)) ≠ Set.univ
  rw [Set.range_comp, ← e.image_closure]
  exact fun H => h (e.injective.image_injective (H.trans (by rw [Set.image_univ, Set.range_eq_univ.mpr e.surjective])))

#print axioms incidence_of_dimension
end HartshorneC.OddGrid
