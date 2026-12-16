module

public import HartshorneC.IncidenceBertiniIntersectionTopology

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial
open Stacks.ProjectiveCohomology Stacks.ProjectiveChart

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k]

/-- A point outside a closed set admits a homogeneous separator. -/
theorem incidenceGeo_exists_separator (D : Set (ProjectiveSpectrum (grading k)))
    (hD : IsClosed D) (x : ProjectiveSpectrum (grading k)) (hx : x ∉ D) :
    ∃ (d : ℕ) (F : Poly k), F.IsHomogeneous d ∧
      (∀ y ∈ D, F ∈ y.asHomogeneousIdeal.toIdeal) ∧ F ∉ x.asHomogeneousIdeal.toIdeal := by
  let I := ProjectiveSpectrum.vanishingIdeal D
  have hn : x ∉ ProjectiveSpectrum.zeroLocus (grading k) (I : Set (Poly k)) := by
    rwa [ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, hD.closure_eq]
  rw [ProjectiveSpectrum.mem_zeroLocus] at hn
  obtain ⟨F, hF, hxF⟩ := Set.not_subset.mp hn
  obtain ⟨d, hd⟩ : ∃ d, (DirectSum.decompose (grading k) F d : Poly k) ∉
      x.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    exact hxF ((x.asHomogeneousIdeal.isHomogeneous.mem_iff (grading k)).mpr h)
  let G := DirectSum.decompose (grading k) F d
  have hG : (G : Poly k) ∈ I := (I.isHomogeneous.mem_iff (grading k)).mp hF d
  exact ⟨d, G, G.property, (ProjectiveSpectrum.mem_vanishingIdeal D _).mp hG, hd⟩

/-- A homogeneous form of any sufficiently large degree can vanish on a
closed set and be nonvanishing at finitely many closed points off it. -/
theorem incidenceGeo_exists_homogeneous_avoiding (D : Set (ProjectiveSpectrum (grading k)))
    (hD : IsClosed D) (T : Finset (ProjectiveSpectrum (grading k)))
    (hT : ∀ x ∈ T, IsClosed ({x} : Set (ProjectiveSpectrum (grading k))))
    (hdisj : ∀ x ∈ T, x ∉ D) :
    ∃ B : ℕ, ∀ e ≥ B, ∃ F : Poly k, F.IsHomogeneous e ∧
      (∀ x ∈ D, F ∈ x.asHomogeneousIdeal.toIdeal) ∧
      ∀ x ∈ T, F ∉ x.asHomogeneousIdeal.toIdeal := by
  classical
  have hsep (x : T) : ∃ (d : ℕ) (F : Poly k), F.IsHomogeneous d ∧
      (∀ y ∈ D, F ∈ y.asHomogeneousIdeal.toIdeal) ∧
      (∀ y ∈ T, y ≠ x.val → F ∈ y.asHomogeneousIdeal.toIdeal) ∧
      F ∉ x.val.asHomogeneousIdeal.toIdeal := by
    let V : Set (ProjectiveSpectrum (grading k)) := ↑(T.erase x.val)
    have hV : IsClosed V := by
      have h := (T.erase x.val).finite_toSet.isClosed_biUnion (f := fun y => {y})
        (fun y hy => hT y (Finset.mem_erase.mp hy).2)
      simpa only [Set.biUnion_of_singleton] using h
    have hx : x.val ∉ D ∪ V := by
      simpa [V] using hdisj x.val x.property
    obtain ⟨d, F, hF, hz, hn⟩ := incidenceGeo_exists_separator (D ∪ V) (hD.union hV) x.val hx
    exact ⟨d, F, hF, fun y hy => hz y (Or.inl hy),
      fun y hy hne => hz y (Or.inr (Finset.mem_erase.mpr ⟨hne, hy⟩)), hn⟩
  choose d F hF hFD hFT hFn using hsep
  have hc (x : T) : ∃ j : Fin 4, X j ∉ x.val.asHomogeneousIdeal.toIdeal := by
    obtain ⟨j, hj⟩ := exists_projectivePointRing_coordinate_ne_zero
      (show polynomialP3 (.of k) from x.val)
    exact ⟨j, fun h => hj (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩
  choose j hj using hc
  refine ⟨Finset.univ.sup d, fun e he => ?_⟩
  have hd (x : T) : d x ≤ e := (Finset.le_sup (Finset.mem_univ x)).trans he
  let G (x : T) : Poly k := F x * X (j x) ^ (e - d x)
  have hG (x : T) : (G x).IsHomogeneous e := by
    simpa [G, Nat.add_sub_of_le (hd x)] using
      (hF x).mul ((isHomogeneous_X (R := k) (j x)).pow (e - d x))
  refine ⟨∑ x : T, G x, IsHomogeneous.sum _ _ _ (fun x _ => hG x), ?_, ?_⟩
  · intro y hy
    exact y.asHomogeneousIdeal.toIdeal.sum_mem fun x _ =>
      y.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hFD x y hy)
  · intro y hy h
    let J := y.asHomogeneousIdeal.toIdeal
    let b : T := ⟨y, hy⟩
    have hb : (Ideal.Quotient.mk J) (∑ x : T, G x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_sum, Finset.sum_eq_single b] at hb
    · have hGb : G b ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hb
      rcases y.isPrime.mem_or_mem hGb with hFmem | hXmem
      · exact hFn b hFmem
      · exact hj b (y.isPrime.mem_of_pow_mem _ hXmem)
    · intro x _ hne
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact J.mul_mem_right _ (hFT x y hy (fun eq => hne (Subtype.ext eq.symm)))
    · simp


/-- Arbitrary zero and nonzero conditions on a finite set of closed points
can be imposed in sufficiently high degree together with vanishing on a
fixed closed set, provided no required nonzero point lies in that set. -/
theorem incidenceGeo_exists_homogeneous_prescribedSupport
    (D : Set (ProjectiveSpectrum (grading k))) (hD : IsClosed D)
    (T : Finset (ProjectiveSpectrum (grading k)))
    (hT : ∀ x ∈ T, IsClosed ({x} : Set (ProjectiveSpectrum (grading k))))
    (P : ProjectiveSpectrum (grading k) → Prop)
    (hP : ∀ x ∈ T, P x → x ∉ D) :
    ∃ B : ℕ, ∀ e ≥ B, ∃ F : Poly k, F.IsHomogeneous e ∧
      (∀ x ∈ D, F ∈ x.asHomogeneousIdeal.toIdeal) ∧
      ∀ x ∈ T, F ∉ x.asHomogeneousIdeal.toIdeal ↔ P x := by
  classical
  let Z := T.filter fun x => ¬ P x
  let S := T.filter P
  have hZ : IsClosed (↑Z : Set (ProjectiveSpectrum (grading k))) := by
    have h := Z.finite_toSet.isClosed_biUnion (f := fun x => {x})
      (fun x hx => hT x (Finset.mem_filter.mp hx).1)
    simpa only [Set.biUnion_of_singleton] using h
  have hs (x : ProjectiveSpectrum (grading k)) (hx : x ∈ S) : x ∉ D ∪ ↑Z := by
    rcases Finset.mem_filter.mp hx with ⟨hxT, hp⟩
    exact fun h => h.elim (hP x hxT hp) (fun hz => (Finset.mem_filter.mp hz).2 hp)
  obtain ⟨B, hB⟩ := incidenceGeo_exists_homogeneous_avoiding (D ∪ ↑Z) (hD.union hZ) S
    (fun x hx => hT x (Finset.mem_filter.mp hx).1) hs
  refine ⟨B, fun e he => ?_⟩
  obtain ⟨F, hF, hz, hn⟩ := hB e he
  refine ⟨F, hF, fun x hx => hz x (Or.inl hx), fun x hx => ?_⟩
  exact ⟨fun h => by
      by_contra hp
      exact h (hz x (Or.inr (Finset.mem_filter.mpr ⟨hx, hp⟩))),
    fun hp => hn x (Finset.mem_filter.mpr ⟨hx, hp⟩)⟩

end HartshorneC
