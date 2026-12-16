module

public import HartshorneC.IncidencePrimeCoordinates

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial
open scoped Matrix

variable {K α : Type} [Field K]

/-- A polynomial chart of a stratum, together with the linear space of
admissible corrections on that stratum. -/
structure PrimeSurfaceChart (L : α → LineFrame K) (covector : α → Fin 2 → Fin 4 → K) where
  dim : ℕ
  coordinate : Fin 4 → MvPolynomial (Fin dim) K
  missed : Finset α
  values : Submodule K (Fin 4 → K)
  dim_lt : dim < Module.finrank K values
  point_ne_zero : ∀ x : Fin dim → K, (fun j => eval x (coordinate j)) ≠ 0
  values_annihilate : ∀ a ∉ missed, ∀ g w, w ∈ values → covector a g ⬝ᵥ w = 0

namespace PrimeSurfaceChart

variable {L : α → LineFrame K} {covector : α → Fin 2 → Fin 4 → K}
variable (C : PrimeSurfaceChart L covector)

def substitute : Poly K →+* MvPolynomial (Fin C.dim) K :=
  eval₂Hom MvPolynomial.C C.coordinate

def point (x : Fin C.dim → K) : Fin 4 → K := fun j => eval x (C.coordinate j)

theorem eval_substitute (x : Fin C.dim → K) (G : Poly K) :
    eval x (C.substitute G) = eval (C.point x) G := by
  have h : (eval x).comp C.substitute = eval (C.point x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [substitute, eval₂Hom_C]
    · intro j
      simp [substitute, point, eval₂Hom_X']
  exact DFunLike.congr_fun h G

/-- The prime belongs to the open part of the chart where no missed line appears. -/
def relevant (P : Ideal (MvPolynomial (Fin C.dim) K)) : Prop :=
  ∀ a ∈ C.missed, ¬ Ideal.map C.substitute (L a).homogeneousIdeal ≤ P

theorem relevant_of_le {P Q : Ideal (MvPolynomial (Fin C.dim) K)} (h : Q ≤ P)
    (hP : C.relevant P) : C.relevant Q :=
  fun a ha hQ => hP a ha (hQ.trans h)

theorem relevant_eval_iff (x : Fin C.dim → K) :
    C.relevant (RingHom.ker (eval x)) ↔ ∀ a ∈ C.missed, C.point x ∉ (L a).frameSpan := by
  have he (a : α) : Ideal.map C.substitute (L a).homogeneousIdeal ≤ RingHom.ker (eval x) ↔
      C.point x ∈ (L a).frameSpan := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    have hcomp : (eval x).comp C.substitute = eval (C.point x) :=
      RingHom.ext (C.eval_substitute x)
    rw [hcomp]
    refine ⟨?_, (L a).homogeneousIdeal_le_eval_ker⟩
    intro h
    by_contra hn
    obtain ⟨ℓ, hm, _, hv⟩ := (L a).exists_separatingLinearPolynomial (C.point x) hn
    exact hv (h hm)
  simp only [relevant, he]

/-- The number of independent coordinate cuts made on the chart. -/
def cutCount (i : ℕ) : ℕ :=
  Module.finrank K C.values - Module.finrank K (primeCoordinateSpace C.values i)

def cutIdeal (H : Fin 4 → Poly K) (i : ℕ) : Ideal (MvPolynomial (Fin C.dim) K) :=
  primeCutIdeal (fun j => C.substitute (H j)) i

def cutHeight (H : Fin 4 → Poly K) (i : ℕ) : Prop :=
  ∀ P : Ideal (MvPolynomial (Fin C.dim) K), P.IsPrime → C.relevant P →
    C.cutIdeal H i ≤ P → (C.cutCount i : ℕ∞) ≤ P.height

theorem cutHeight_zero (H : Fin 4 → Poly K) : C.cutHeight H 0 := by
  intro P _ _ _
  rw [cutCount, primeCoordinateSpace_zero, Nat.sub_self]
  exact zero_le

theorem cutHeight_step (H G : Fin 4 → Poly K) (i : Fin 4) (e : ℕ)
    (hprev : C.cutHeight H i)
    (hretain : ∀ j : Fin 4, (j : ℕ) < i → G j = H j ^ e)
    (hWitness : primeCoordinatePivot C.values i → ∀ Q ∈ (C.cutIdeal H i).minimalPrimes,
      C.relevant Q → C.substitute (G i) ∉ Q) :
    C.cutHeight G ((i : ℕ) + 1) := by
  have hkeep (P : Ideal (MvPolynomial (Fin C.dim) K)) (hp : P.IsPrime)
      (hP : C.cutIdeal G i ≤ P) : C.cutIdeal H i ≤ P := by
    apply (primeCutIdeal_le_iff _ _ _).mpr
    intro j hj
    have he := (primeCutIdeal_le_iff _ _ _).mp hP j hj
    rw [hretain j hj, map_pow] at he
    have hm : C.substitute (H j) ∈ P.radical := ⟨e, he⟩
    rwa [hp.radical] at hm
  intro P hp hP hnew
  by_cases h : primeCoordinatePivot C.values i
  · have hb : C.cutCount ((i : ℕ) + 1) ≤ C.cutCount i + 1 := by
      unfold cutCount
      have := primeCoordinateSpace_finrank_le_succ C.values i
      omega
    have hstep := primeCutIdeal_height_succ (fun j => C.substitute (H j))
      (fun j => C.substitute (G j)) i C.relevant
      (fun hle hre => C.relevant_of_le hle hre) (C.cutCount i) hprev hkeep (hWitness h)
      P hp hP hnew
    exact (by exact_mod_cast hb : (C.cutCount ((i : ℕ) + 1) : ℕ∞) ≤
      ((C.cutCount i + 1 : ℕ) : ℕ∞)).trans hstep
  · have he : C.cutCount ((i : ℕ) + 1) = C.cutCount i := by
      rw [cutCount, cutCount, primeCoordinateSpace_succ_of_not_pivot C.values i h]
    rw [he]
    apply hprev P hp hP (hkeep P hp _)
    exact (primeCutIdeal_le_iff _ _ _).mpr (fun j hj =>
      (primeCutIdeal_le_iff _ _ _).mp hnew j (Nat.lt_succ_of_lt hj))

theorem exists_witnesses [IsAlgClosed K] (H : Fin 4 → Poly K) (i : Fin 4) :
    ∃ T : Finset (Fin 4 → K),
      (∀ w ∈ T, w ≠ 0 ∧ ∀ a ∈ C.missed, w ∉ (L a).frameSpan) ∧
      ∀ Q ∈ (C.cutIdeal H i).minimalPrimes, C.relevant Q →
        ∃ w ∈ T, ∀ G : Poly K, C.substitute G ∈ Q → eval w G = 0 := by
  classical
  obtain ⟨T, hT, hQ⟩ := exists_primeCutWitnesses (C.cutIdeal H i) C.missed
    (fun a => Ideal.map C.substitute (L a).homogeneousIdeal)
  refine ⟨T.image C.point, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨C.point_ne_zero x, (C.relevant_eval_iff x).mp (hT x hx)⟩
  · intro Q hQ' hrel
    obtain ⟨x, hx, hxQ⟩ := hQ Q hQ' hrel
    refine ⟨C.point x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, fun G hG => ?_⟩
    rw [← C.eval_substitute x G]
    exact hxQ hG

theorem exists_nonvanishing_coordinate (H : Fin 4 → Poly K) (h : C.cutHeight H 4)
    (x : Fin C.dim → K) (hx : ∀ a ∈ C.missed, C.point x ∉ (L a).frameSpan) :
    ∃ j, eval (C.point x) (H j) ≠ 0 := by
  by_contra! hzero
  let P := RingHom.ker (eval x)
  have hp : P.IsPrime := RingHom.ker_isPrime _
  have hP : C.cutIdeal H 4 ≤ P := by
    apply (primeCutIdeal_le_iff _ _ _).mpr
    intro j _
    change eval x (C.substitute (H j)) = 0
    rw [C.eval_substitute]
    exact hzero j
  have hlo := h P hp ((C.relevant_eval_iff x).mpr hx) hP
  have hhi := primeCut_height_le_vars P hp
  rw [cutCount, primeCoordinateSpace_four, finrank_bot, Nat.sub_zero] at hlo
  exact (not_le_of_gt C.dim_lt) (by exact_mod_cast hlo.trans hhi)

end PrimeSurfaceChart

end HartshorneC
