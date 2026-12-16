module

public import HartshorneC.LineObstruction
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import StacksFrontier.RingTheory.Koszul.FlatQuotient

@[expose] public noncomputable section

open MvPolynomial

namespace HartshorneC

/-- The kernel of reducing polynomial coefficients is the extension
of the coefficient kernel. -/
theorem polynomial_map_ker_eq_extended {A K σ : Type} [CommRing A] [CommRing K]
    (red : A →+* K) :
    RingHom.ker (MvPolynomial.map (σ := σ) red) =
      (RingHom.ker red).map (algebraMap A (MvPolynomial σ A)) := by
  rw [MvPolynomial.algebraMap_eq]
  have hspan : (RingHom.ker red).map (C : A →+* MvPolynomial σ A) =
      Ideal.span (C '' (RingHom.ker red : Set A)) := by rw [← Ideal.map_span, Ideal.span_eq]
  rw [hspan]
  refine le_antisymm (fun q hq => ?_) ?_
  · have hc (s : σ →₀ ℕ) : red (q.coeff s) = 0 := by
      rw [← MvPolynomial.coeff_map, show MvPolynomial.map red q = 0 from hq,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [q.as_sum]
    refine Ideal.sum_mem _ fun s _ => ?_
    rw [MvPolynomial.monomial_eq]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span ⟨_, RingHom.mem_ker.mpr (hc s), rfl⟩)
  · rw [Ideal.span_le]
    rintro q ⟨a, ha, rfl⟩
    change MvPolynomial.map red (C a) = 0
    rw [MvPolynomial.map_C, RingHom.mem_ker.mp ha, map_zero]

/-- A polynomial whose reduction over the residue field is nonzero cuts out
a flat quotient of the polynomial algebra over a nilpotent thickening. -/
theorem flat_polynomial_quotient_of_nonzero_reduction {A K σ : Type}
    [CommRing A] [Field K] [Finite σ] (red : A →+* K)
    (hs : Function.Surjective red) (hI : RingHom.ker red ≤ nilradical A)
    (q : MvPolynomial σ A) (hq : MvPolynomial.map red q ≠ 0) :
    Module.Flat A (MvPolynomial σ A ⧸ Ideal.span {q}) := by
  let B := MvPolynomial σ A
  let I := RingHom.ker red
  let J := I.map (algebraMap A B)
  let q₀ : B ⧸ J := Ideal.Quotient.mk J q
  have hker : RingHom.ker (MvPolynomial.map (σ := σ) red) = J :=
    polynomial_map_ker_eq_extended red
  let ρ : B ⧸ J →+* MvPolynomial σ K :=
    Ideal.Quotient.lift J (MvPolynomial.map red) (fun x hx => RingHom.mem_ker.mp (hker.symm ▸ hx))
  have hρ : Function.Injective ρ := RingHom.lift_injective_of_ker_le_ideal _ _ hker.le
  have hreg : IsSMulRegular (B ⧸ J) q₀ := by
    intro x y he
    apply hρ
    change q₀ * x = q₀ * y at he
    have hh := congrArg ρ he
    rw [map_mul, map_mul] at hh
    exact mul_left_cancel₀ (show ρ q₀ ≠ 0 from hq) hh
  let f : Fin 1 → B := fun _ => q
  let f₀ : Fin 1 → B ⧸ J := fun _ => q₀
  have hw : RingTheory.Sequence.IsWeaklyRegular (B ⧸ J) (List.ofFn f₀) := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact hreg
  have hqr : RingTheory.Sequence.IsQuasiRegular (B ⧸ J) (List.ofFn f₀) :=
    Koszul.isQuasiRegular_of_isH1RegularOn
      ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 hw).isH1RegularOn)
  have : I.IsMaximal := RingHom.ker_isMaximal_of_surjective red hs
  let := Ideal.Quotient.field I
  have hf : Module.Flat (A ⧸ I) ((B ⧸ J) ⧸ Ideal.span (Set.range f₀)) := Module.Flat.of_free
  have hrange : Set.range f = {q} := Set.range_eq_singleton (fun _ => rfl)
  have h := Koszul.flat_quotient_span_of_isQuasiRegular_of_locallyNilpotent I hI f hqr hf
  rwa [hrange] at h

/-- Over a principal truncation of a DVR, nonzero reduction is enough for
flatness of a polynomial hypersurface quotient. -/
theorem flat_trunc_polynomial_quotient {R K σ : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Finite σ] {π : R} (hπ : Irreducible π)
    {n : ℕ} (hn : 0 < n) {red : R →+* K} (hred : Function.Surjective red) (hredπ : red π = 0)
    (q : MvPolynomial σ (Trunc π n)) (hq : MvPolynomial.map (truncRed red hredπ hn) q ≠ 0) :
    Module.Flat (Trunc π n) (MvPolynomial σ (Trunc π n) ⧸ Ideal.span {q}) := by
  have hI : RingHom.ker (truncRed red hredπ hn) ≤ nilradical (Trunc π n) := by
    rw [truncRed_ker hred hπ hredπ hn, Ideal.span_singleton_le_iff_mem, mem_nilradical]
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  exact flat_polynomial_quotient_of_nonzero_reduction _ (truncRed_surjective hred hredπ hn) hI q hq

end HartshorneC
