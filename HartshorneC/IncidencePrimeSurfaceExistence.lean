module

public import HartshorneC.IncidencePrimeAlgebraicInterpolation
public import HartshorneC.IncidencePrimeSurfaceSmooth

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial

variable {K E : Type} [Field K] [Field E]

private theorem reflects_annihilatesForms (L : LineFrame K) (f : K →+* E)
    (c : Fin 4 → K) (G : Fin 4 → Poly K)
    (h : (L.map f).annihilatesForms (f ∘ c) (fun j => MvPolynomial.map f (G j))) :
    L.annihilatesForms c G := by
  change ∑ j, C (c j) * L.lineGradedMap (G j) = 0
  apply MvPolynomial.map_injective f f.injective
  simpa only [LineFrame.annihilatesForms, Function.comp_apply, map_sum, map_mul, map_zero,
    MvPolynomial.map_C, ← LineFrame.lineGradedMap_map] using h

variable {p : ℕ} [Fact p.Prime] {α : Type}
variable [Fintype K] [CharP K p] [CharP E p] [Fintype α]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E]
variable [IsScalarTower (ZMod p) K E] [Algebra.IsAlgebraic K E] [IsAlgClosed E]

/-- Over the prime field one can construct a projectively nonvanishing
homogeneous polynomial vector that satisfies the restrictions of the
Frobenius-stable line family. The hypotheses on the lines are geometric,
expressed in an algebraic closure of the finite field of their frames. -/
theorem exists_primeSurfaceForms_of_frobeniusStable
    (L : α → LineFrame K)
    (hF : ∀ a, ∃ b, (L a).map (frobenius K p) = L b)
    (hInd : ∀ a, ((L a).map (algebraMap K E)).independent)
    (hDistinct : Function.Injective (fun a => ((L a).map (algebraMap K E)).frameSpan))
    (hTriple : ∀ v : Fin 4 → E, v ≠ 0 → ∀ a b c,
      v ∈ ((L a).map (algebraMap K E)).frameSpan →
      v ∈ ((L b).map (algebraMap K E)).frameSpan →
      v ∈ ((L c).map (algebraMap K E)).frameSpan →
        a = b ∨ a = c ∨ b = c) :
    ∃ (d : ℕ) (H : Fin 4 → Poly (ZMod p)), 0 < d ∧
      (∀ j, (H j).IsHomogeneous d) ∧
      (∀ a, (L a).primeFormCompatible p (fun j => MvPolynomial.map (algebraMap (ZMod p) K) (H j))) ∧
      ∀ v : Fin 4 → AlgebraicClosure (ZMod p), v ≠ 0 → ∃ j, aeval v (H j) ≠ 0 := by
  classical
  let eK := frobeniusEquiv K p
  let eE := frobeniusEquiv E p
  let R (a : α) := (L a).map eK.symm.toRingHom
  let L' (a : α) := (L a).map (algebraMap K E)
  let R' (a : α) := (R a).map (algebraMap K E)
  have hr (a : α) : (R a).map (frobenius K p) = L a := by
    change ((L a).map eK.symm.toRingHom).map eK.toRingHom = L a
    rw [LineFrame.primeMap_comp]
    have he : eK.toRingHom.comp eK.symm.toRingHom = RingHom.id K :=
      RingHom.ext eK.apply_symm_apply
    rw [he]
    cases L a
    rfl
  have hr' (a : α) : (R' a).map eE.toRingHom = L' a := by
    change ((R a).map (algebraMap K E)).map (frobenius E p) = L' a
    rw [LineFrame.primeFrobenius_map, hr]
  have hpair (a : α) : ∃ b, (L a).map (frobenius K p) = L b ∧
      (R a).map (frobenius K p) = R b := by
    obtain ⟨b, hb⟩ := hF a
    refine ⟨b, hb, ?_⟩
    rw [hr a]
    apply LineFrame.primeMap_injective (frobenius K p)
    rw [hb, hr b]
  obtain ⟨m, _, hm⟩ := FiniteField.card K p
  have hfixed (a : α) (g : Fin 2) (j : Fin 4) :
      primeFrameCovector (R' a) g j ^ (p ^ (m : ℕ)) = primeFrameCovector (R' a) g j := by
    change (primeFrameCovector ((R a).map (algebraMap K E)) g j) ^ (p ^ (m : ℕ)) = _
    rw [primeFrameCovector_map, Function.comp_apply, ← map_pow, ← hm, FiniteField.pow_card]
  let _ : Fintype (PrimeChartIndex L') := Fintype.ofFinite _
  obtain ⟨d, H, hd, hH, hadm, hZ⟩ := exists_primeForms_of_chartCover (algebraMap (ZMod p) E)
    (primeStratumCharts L' R' eE hr' hInd)
    (primeStratumCharts_cover L' R' eE hr' hInd hDistinct hTriple)
    m m.pos hfixed (primeCorrectionExists_of_algebraicExtension L R hpair)
  refine ⟨d, H, hd, hH, ?_, ?_⟩
  · intro a
    have hAnn (g : Fin 2) : (L a).annihilatesForms (primeFrameCovector (R a) g)
        (fun j => MvPolynomial.map (algebraMap (ZMod p) K) (H j)) := by
      apply reflects_annihilatesForms (L a) (algebraMap K E)
      simp only [map_map, ← IsScalarTower.algebraMap_eq (ZMod p) K E, ← primeFrameCovector_map]
      exact hadm a g
    refine ⟨(R a).first, (R a).second, ?_, ?_, hAnn 0, hAnn 1⟩
    · intro j
      exact congrArg (fun A : LineFrame K => A.first j) (hr a)
    · intro j
      exact congrArg (fun A : LineFrame K => A.second j) (hr a)
  · intro v hv
    have hZE (x : Fin 4 → E) (hx : x ≠ 0) : ∃ j, aeval x (H j) ≠ 0 := by
      simpa only [eval_map, aeval_def] using hZ x hx
    simpa only [eval_map, aeval_def] using forms_noCommonProjectiveZero_baseChange H hZE
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) v hv

end HartshorneC
