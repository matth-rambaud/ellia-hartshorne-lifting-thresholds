module

public import HartshorneC.IncidencePrimeChartCover
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace HartshorneC

open scoped Matrix

variable {K E T α : Type} [Field K] [Field E] [Field T]

theorem LineFrame.primeMap_comp (L : LineFrame K) (f : K →+* E) (g : E →+* T) :
    (L.map f).map g = L.map (g.comp f) := by
  cases L
  rfl

theorem LineFrame.primeMap_injective (f : K →+* E) :
    Function.Injective (LineFrame.map f : LineFrame K → LineFrame E) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  have h₁ : a = c := funext (fun j => f.injective (congrArg (fun A : LineFrame E => A.first j) he))
  have h₂ : b = d := funext (fun j => f.injective (congrArg (fun A : LineFrame E => A.second j) he))
  rw [h₁, h₂]

theorem primeFrameCovector_map (A : LineFrame K) (f : K →+* E) (g : Fin 2) :
    primeFrameCovector (A.map f) g = f ∘ primeFrameCovector A g := by
  fin_cases g <;> rfl

theorem LineFrame.primeFrameSpan_map_mem (A : LineFrame K) (f : K →+* E)
    {v : Fin 4 → K} (hv : v ∈ A.frameSpan) :
    f ∘ v ∈ (A.map f).frameSpan := by
  obtain ⟨s, t, hs⟩ := (A.mem_frameSpan_iff v).mp hv
  exact ((A.map f).mem_frameSpan_iff _).mpr ⟨f s, f t, by rw [A.atCoords_map_ringHom, hs]⟩

section PrimeFrobenius

variable {p : ℕ} [Fact p.Prime] [CharP K p] [CharP E p]

theorem LineFrame.primeFrobenius_map (L : LineFrame K) (f : K →+* E) :
    (L.map f).map (frobenius E p) = (L.map (frobenius K p)).map f := by
  rw [L.primeMap_comp, L.primeMap_comp]
  congr 1
  ext x
  exact (map_pow f x p).symm

variable [Finite E] [Algebra (ZMod p) E]

/-- Over a finite extension of the prime field, simultaneous stability of
frames under Frobenius implies stability under every Galois automorphism. -/
theorem primeFramePair_stable_galois (L R : α → LineFrame E)
    (hF : ∀ a, ∃ b, (L a).map (frobenius E p) = L b ∧ (R a).map (frobenius E p) = R b) :
    ∀ (σ : Gal(E/ZMod p)) a, ∃ b, (L b).map σ.toRingHom = L a ∧ (R b).map σ.toRingHom = R a := by
  let e := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E
  have he : e.toRingHom = frobenius E p := by
    ext x
    change e x = x ^ p
    rw [show e x = x ^ Fintype.card (ZMod p) from rfl, ZMod.card]
  have hpow (n : ℕ) (a : α) : ∃ b,
      (L a).map (e ^ n).toRingHom = L b ∧ (R a).map (e ^ n).toRingHom = R b := by
    induction n generalizing a with
    | zero => exact ⟨a, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨b, hbL, hbR⟩ := hF a
      obtain ⟨c, hcL, hcR⟩ := ih b
      have hcomp (A : LineFrame E) :
          A.map (e ^ (n + 1)).toRingHom = (A.map e.toRingHom).map (e ^ n).toRingHom := by
        rw [pow_succ, A.primeMap_comp]
        rfl
      exact ⟨c, by rw [hcomp, he, hbL, hcL], by rw [hcomp, he, hbR, hcR]⟩
  intro σ a
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (ZMod p) E).2 σ.symm
  change e ^ n.val = σ.symm at hn
  obtain ⟨b, hbL, hbR⟩ := hpow n a
  rw [hn] at hbL hbR
  have hback (A B : LineFrame E) (h : A.map σ.symm.toRingHom = B) : B.map σ.toRingHom = A := by
    rw [← h, A.primeMap_comp]
    have heq : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id E := RingHom.ext σ.apply_symm_apply
    rw [heq]
    cases A
    rfl
  exact ⟨b, hback _ _ hbL, hback _ _ hbR⟩

end PrimeFrobenius

end HartshorneC
