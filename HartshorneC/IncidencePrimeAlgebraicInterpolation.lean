module

public import HartshorneC.IncidencePrimeFiniteInterpolation
public import HartshorneC.IncidencePrimeFrobenius
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {K E α : Type}
variable [Field K] [Finite K] [CharP K p] [Field E] [Fintype α]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E]
variable [IsScalarTower (ZMod p) K E] [Algebra.IsAlgebraic K E]

/-- Polynomial-vector correction at finitely many points of an algebraic
extension. The points and one admissible vector at each point determine a
finite intermediate field in which to perform Galois descent. -/
theorem primeCorrectionExists_of_algebraicExtension (L R : α → LineFrame K)
    (hF : ∀ a, ∃ b, (L a).map (frobenius K p) = L b ∧ (R a).map (frobenius K p) = R b) :
    primeCorrectionExists (fun a => (L a).map (algebraMap K E))
      (fun a => primeFrameCovector ((R a).map (algebraMap K E)))
      (algebraMap (ZMod p) E) := by
  classical
  let LE (a : α) := (L a).map (algebraMap K E)
  let RE (a : α) := (R a).map (algebraMap K E)
  intro T i hT
  choose w hw using fun r : T => (hT r r.property).2
  let pointCoeff : T × Fin 4 → E := fun r => r.1.val r.2
  let vectorCoeff : T × Fin 4 → E := fun r => w r.1 r.2
  let s := Set.range pointCoeff ∪ Set.range vectorCoeff
  have hs : s.Finite := (Set.finite_range pointCoeff).union (Set.finite_range vectorCoeff)
  let _ : Fintype s := hs.fintype
  let M := IntermediateField.adjoin K s
  let _ : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral (R := K) x)
  let _ : Finite M := Finite.of_injective _ (Module.finBasis K M).equivFun.injective
  let _ : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  let u := algebraMap K M
  let j := algebraMap M E
  have : CharP M p := charP_of_injective_ringHom u.injective p
  have hcomp : j.comp u = algebraMap K E := (IsScalarTower.algebraMap_eq K M E).symm
  have hbase : j.comp (algebraMap (ZMod p) M) = algebraMap (ZMod p) E :=
    (IsScalarTower.algebraMap_eq (ZMod p) M E).symm
  let LM (a : α) := (L a).map u
  let RM (a : α) := (R a).map u
  let cM (a : α) := primeFrameCovector (RM a)
  have hLM (a) : (LM a).map j = LE a := by
    change ((L a).map u).map j = (L a).map (algebraMap K E)
    rw [LineFrame.primeMap_comp, hcomp]
  have hRM (a) : (RM a).map j = RE a := by
    change ((R a).map u).map j = (R a).map (algebraMap K E)
    rw [LineFrame.primeMap_comp, hcomp]
  have hcov (a g) : j ∘ cM a g = primeFrameCovector (RE a) g := by
    change j ∘ primeFrameCovector (RM a) g = _
    rw [← primeFrameCovector_map, hRM]
  have hF' (a) : ∃ b, (LM a).map (frobenius M p) = LM b ∧
      (RM a).map (frobenius M p) = RM b := by
    obtain ⟨b, hbL, hbR⟩ := hF a
    refine ⟨b, ?_, ?_⟩
    · change ((L a).map u).map (frobenius M p) = (L b).map u
      rw [LineFrame.primeFrobenius_map, hbL]
    · change ((R a).map u).map (frobenius M p) = (R b).map u
      rw [LineFrame.primeFrobenius_map, hbR]
  have hline (σ : Gal(M/ZMod p)) (a : α) (g : Fin 2) :
      ∃ b g', (LM b).map σ.toRingHom = LM a ∧ σ.toRingHom ∘ cM b g' = cM a g := by
    obtain ⟨b, hbL, hbR⟩ := primeFramePair_stable_galois LM RM hF' σ a
    refine ⟨b, g, hbL, ?_⟩
    change σ.toRingHom ∘ primeFrameCovector (RM b) g = primeFrameCovector (RM a) g
    rw [← primeFrameCovector_map, hbR]
  let vM (r : T) (l : Fin 4) : M :=
    ⟨r.val l, IntermediateField.subset_adjoin K s (Or.inl ⟨(r, l), rfl⟩)⟩
  let wM (r : T) (l : Fin 4) : M :=
    ⟨w r l, IntermediateField.subset_adjoin K s (Or.inr ⟨(r, l), rfl⟩)⟩
  have hpts (r : T) : vM r ≠ 0 ∧ primePointAllows LM cM i (vM r) := by
    have hv (r : T) : j ∘ vM r = r.val := rfl
    have hw' (r : T) : j ∘ wM r = w r := rfl
    refine ⟨?_, wM r, ?_, ?_, ?_⟩
    · intro he
      apply (hT r.val r.property).1
      funext l
      have h := congrArg (fun x : Fin 4 → M => j (x l)) he
      have hl := congrFun (hv r) l
      change r.val l = 0
      rw [← hl]
      simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using h
    · intro l hl
      apply j.injective
      rw [map_zero]
      exact (hw r).1 l hl
    · intro he
      have hl := congrFun (hw' r) i
      apply (hw r).2.1
      rw [← hl]
      simpa only [Function.comp_apply, map_zero] using congrArg j he
    · intro a g ha
      have he := (LM a).primeFrameSpan_map_mem j ha
      rw [hLM, hv] at he
      apply j.injective
      rw [map_zero, j.map_dotProduct, hcov, hw']
      exact (hw r).2.2 a g he
  let U := Finset.univ.image vM
  obtain ⟨B, hB⟩ := primeCorrectionExists_of_finiteGalois hline U i (by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact hpts r)
  refine ⟨B, ?_⟩
  intro D hD F hF
  obtain ⟨G, hG, hG₀, hadm, heval⟩ := hB D hD F hF
  refine ⟨G, hG, hG₀, ?_, ?_⟩
  · intro a g
    have h := (LM a).annihilatesForms_map j _ _ (hadm a g)
    rw [hLM, hcov] at h
    simpa only [map_map, hbase] using h
  · intro v hv hzero
    let r : T := ⟨v, hv⟩
    have hU : vM r ∈ U := Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    apply heval (vM r) hU
    apply j.injective
    rw [map_zero, map_eval, map_map, hbase]
    exact hzero

end HartshorneC
