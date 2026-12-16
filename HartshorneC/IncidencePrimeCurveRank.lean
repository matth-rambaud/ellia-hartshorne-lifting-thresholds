module

public import HartshorneC.IncidencePrimeCurveLocalJet
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public noncomputable section

open Set AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing

namespace HartshorneC.PrimeCurveRank

section Linear

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

def badPair (v w : V) : Prop := v = 0 ∨ w ∈ Submodule.span K {v}

def badTriple (v w z : V) : Prop :=
  badPair (K := K) v w ∨ z ∈ Submodule.span K {v} ⊔ Submodule.span K {w}

theorem linearIndependent_pair_iff (v w : V) :
    LinearIndependent K (![v, w] : Fin 2 → V) ↔ ¬ badPair (K := K) v w := by
  have hr : Set.range (![v] : Fin 1 → V) = {v} := by
    ext t
    simp
  have he : (![v, w] : Fin 2 → V) = Fin.snoc ![v] w := by
    ext j
    fin_cases j <;> rfl
  rw [he, linearIndependent_finSnoc, hr, linearIndependent_unique_iff]
  exact not_or.symm

theorem linearIndependent_triple_iff (v w z : V) :
    LinearIndependent K (![v, w, z] : Fin 3 → V) ↔ ¬ badTriple (K := K) v w z := by
  have hr : Set.range (![v, w] : Fin 2 → V) = {v, w} := by
    ext t
    simp [or_comm]
  have he : (![v, w, z] : Fin 3 → V) = Fin.snoc ![v, w] z := by
    ext j
    fin_cases j <;> rfl
  rw [he, linearIndependent_finSnoc, hr, Submodule.span_insert, linearIndependent_pair_iff]
  exact not_or.symm

theorem linearIndependent_scaled_map_iff {ι : Type*} [Fintype ι] (v : ι → V)
    (f : V →ₗ[K] W) (hf : Function.Injective f) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    LinearIndependent K (fun i => c i • f (v i)) ↔ LinearIndependent K v := by
  classical
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    have he : ∑ j, (g j / c j) • (c j • f (v j)) = 0 := by
      simp only [smul_smul, div_mul_cancel₀ _ (hc _), ← map_smul, ← map_sum, hg, map_zero]
    exact (div_eq_zero_iff.mp (h _ he i)).resolve_right (hc i)
  · intro h g hg i
    have he : ∑ j, (g j * c j) • v j = 0 := by
      apply hf
      simpa only [map_sum, map_smul, ← smul_smul, map_zero] using hg
    exact (mul_eq_zero.mp (h _ he i)).resolve_right (hc i)

theorem badPair_scaled_map_iff (v w : V) (f : V →ₗ[K] W) (hf : Function.Injective f)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    badPair (K := K) (a • f v) (b • f w) ↔ badPair (K := K) v w := by
  have h := linearIndependent_scaled_map_iff ![v, w] f hf ![a, b]
    (fun j => by fin_cases j <;> assumption)
  have he : (fun i => (![a, b] : Fin 2 → K) i • f (![v, w] i)) =
      ![a • f v, b • f w] := by ext j; fin_cases j <;> rfl
  rw [he, linearIndependent_pair_iff, linearIndependent_pair_iff] at h
  simpa only [not_not] using not_congr h

theorem badTriple_scaled_map_iff (v w z : V) (f : V →ₗ[K] W) (hf : Function.Injective f)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    badTriple (K := K) (a • f v) (b • f w) (c • f z) ↔ badTriple (K := K) v w z := by
  have h := linearIndependent_scaled_map_iff ![v, w, z] f hf ![a, b, c]
    (fun j => by fin_cases j <;> assumption)
  have he : (fun i => (![a, b, c] : Fin 3 → K) i • f (![v, w, z] i)) =
      ![a • f v, b • f w, c • f z] := by ext j; fin_cases j <;> rfl
  rw [he, linearIndependent_triple_iff, linearIndependent_triple_iff] at h
  simpa only [not_not] using not_congr h

end Linear

section Matrices

variable {K ι : Type*} [Field K]

theorem badPair_iff_minors (v w : ι → K) :
    badPair (K := K) v w ↔ ∀ i j, v i * w j - v j * w i = 0 := by
  constructor
  · rintro (rfl | h) i j
    · simp
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h
      change v i * (r * v j) - v j * (r * v i) = 0
      ring
  · intro h
    by_cases hv : v = 0
    · exact Or.inl hv
    right
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    refine Submodule.mem_span_singleton.mpr ⟨w i / v i, funext fun j => ?_⟩
    change (w i / v i) * v j = w j
    rw [div_mul_eq_mul_div, div_eq_iff hi, mul_comm (w i), mul_comm (w j)]
    exact (sub_eq_zero.mp (h i j)).symm

/-- Dependence of three rows in a three dimensional vector space is the
vanishing of their determinant. -/
theorem badTriple_iff_det (M : Matrix (Fin 3) (Fin 3) K) :
    badTriple (K := K) (M 0) (M 1) (M 2) ↔ M.det = 0 := by
  have he : (![M 0, M 1, M 2] : Fin 3 → Fin 3 → K) = M.row := by
    ext j
    fin_cases j <;> rfl
  have hl := linearIndependent_triple_iff (K := K) (M 0) (M 1) (M 2)
  rw [he, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero] at hl
  simpa only [ne_eq, not_not] using (not_congr hl).symm

end Matrices

section Scheme

variable {X : Scheme} {U : X.Opens}

def evaluate (x : U) : Γ(X, U) →+* ResidueField (X.presheaf.stalk x.val) :=
  (IsLocalRing.residue _).comp (X.presheaf.germ U x.val x.property).hom

theorem evaluate_ne_zero_iff (g : Γ(X, U)) (x : U) :
    evaluate x g ≠ 0 ↔ x.val ∈ X.basicOpen g := by
  rw [X.mem_basicOpen g x.val x.property]
  change ((X.presheaf.germ U x.val x.property).hom g) ∉ RingHom.ker (IsLocalRing.residue _) ↔ _
  rw [IsLocalRing.ker_residue]
  exact IsLocalRing.notMem_maximalIdeal

/-- Equations on an open neighbourhood can prove the closedness of a
locus without any global choice of equations. -/
theorem isClosed_of_local_equations (S : Set X)
    (h : ∀ x ∉ S, ∃ (U : X.Opens) (hx : x ∈ U) (g : Γ(X, U)), evaluate ⟨x, hx⟩ g ≠ 0 ∧
      ∀ y : U, y.val ∈ S → evaluate y g = 0) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, g, hg, hz⟩ := h x hx
  refine Filter.mem_of_superset ((X.basicOpen g).isOpen.mem_nhds ((evaluate_ne_zero_iff g ⟨x, hU⟩).mp hg))
    (fun y hy hs => ?_)
  let z : U := ⟨y, X.basicOpen_le g hy⟩
  exact (evaluate_ne_zero_iff g z).mpr hy (hz z hs)

end Scheme

end HartshorneC.PrimeCurveRank
