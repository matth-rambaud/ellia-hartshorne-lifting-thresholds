module

public import HartshorneC.IncidencePrimeCharts
public import HartshorneC.IncidenceBertiniIntersectionAlgebra
public import HartshorneC.IncidenceInterpolationFrames
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace HartshorneC

open MvPolynomial
open scoped Matrix

variable {K α : Type} [Field K]

def primeFrameCovector (A : LineFrame K) : Fin 2 → Fin 4 → K := ![A.first, A.second]

def primeDotAnnihilator (W : Submodule K (Fin 4 → K)) :
    Submodule K (Fin 4 → K) :=
  W.dualAnnihilator.map (dotProductEquiv K (Fin 4)).symm.toLinearMap

theorem primeDotAnnihilator_apply {W : Submodule K (Fin 4 → K)}
    {u w : Fin 4 → K} (hu : u ∈ W) (hw : w ∈ primeDotAnnihilator W) :
    u ⬝ᵥ w = 0 := by
  obtain ⟨f, hf, rfl⟩ := hw
  rw [dotProduct_comm]
  change dotProductEquiv K (Fin 4) ((dotProductEquiv K (Fin 4)).symm f) u = 0
  rw [LinearEquiv.apply_symm_apply]
  exact (Submodule.mem_dualAnnihilator f).mp hf u hu

theorem finrank_primeDotAnnihilator (W : Submodule K (Fin 4 → K)) :
    Module.finrank K W + Module.finrank K (primeDotAnnihilator W) = 4 := by
  rw [primeDotAnnihilator, LinearEquiv.finrank_map_eq]
  simpa using Subspace.finrank_add_finrank_dualAnnihilator_eq W

theorem primeFrameSpan_finrank_le_two (A : LineFrame K) :
    Module.finrank K A.frameSpan ≤ 2 := by
  have h := A.matrix.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  change Module.finrank K A.matrix.mulVecLin.range ≤ 2
  omega

private theorem frameSpan_finrank_eq_two (A : LineFrame K) (hA : A.independent) :
    Module.finrank K A.frameSpan = 2 := by
  have hinj : Function.Injective A.matrix.mulVecLin :=
    (A.independent_iff_mulVec_injective).mp hA
  have h := A.matrix.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at h
  change Module.finrank K A.matrix.mulVecLin.range = 2
  simpa only [Module.finrank_pi, Fintype.card_fin] using h

private theorem frameSpan_no_le {A B : LineFrame K} (hA : A.independent)
    (hB : B.independent) (hne : B.frameSpan ≠ A.frameSpan) :
    ¬ B.frameSpan ≤ A.frameSpan := by
  intro h
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h hne)
  rw [frameSpan_finrank_eq_two B hB, frameSpan_finrank_eq_two A hA] at this
  omega

theorem primeFrameSpan_map_equiv_iff (A : LineFrame K) (e : K ≃+* K) (v : Fin 4 → K) :
    v ∈ (A.map e.toRingHom).frameSpan ↔ e.symm ∘ v ∈ A.frameSpan := by
  rw [LineFrame.mem_frameSpan_iff, LineFrame.mem_frameSpan_iff]
  constructor
  · rintro ⟨s, t, hs⟩
    refine ⟨e.symm s, e.symm t, ?_⟩
    have h := A.atCoords_map_ringHom e.toRingHom (e.symm s) (e.symm t)
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at h
    funext j
    apply e.injective
    have hh := congrFun (h.symm.trans hs) j
    simpa only [Function.comp_apply, RingEquiv.apply_symm_apply] using hh
  · rintro ⟨s, t, hs⟩
    refine ⟨e s, e t, ?_⟩
    change (A.map e.toRingHom).atCoords (e.toRingHom s) (e.toRingHom t) = v
    rw [A.atCoords_map_ringHom, hs]
    ext j
    simp

theorem primeFrameCovector_mem_frameSpan (A : LineFrame K) (g : Fin 2) :
    primeFrameCovector A g ∈ A.frameSpan := by
  fin_cases g
  · exact A.first_mem_frameSpan
  · exact A.second_mem_frameSpan

section Charts

variable [Fintype α]
variable (L root : α → LineFrame K)

/-- The chart \(X_j=1\) on the complement of the marked lines. -/
def primeOffLineChart (j : Fin 4) : PrimeSurfaceChart L (fun a => primeFrameCovector (root a)) where
  dim := 3
  coordinate := j.insertNth 1 X
  missed := Finset.univ
  values := ⊤
  dim_lt := by simp
  point_ne_zero x h := by
    have he := congrFun h j
    simp at he
  values_annihilate a h := (h (Finset.mem_univ _)).elim

private theorem primeOffLineChart_point (j : Fin 4) (x : Fin 3 → K) :
    (primeOffLineChart L root j).point x = j.insertNth 1 x := by
  funext i
  change eval x (j.insertNth (α := fun _ => MvPolynomial (Fin 3) K) 1 MvPolynomial.X i) = _
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨y, rfl⟩
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, map_one]
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, eval_X]

/-- Either of the two affine coordinate charts of a marked line. -/
def primeSingleLineChart (a : α) (hA : (L a).independent) (b : Bool) :
    PrimeSurfaceChart L (fun a => primeFrameCovector (root a)) := by
  classical
  refine ⟨1, (fun j => if b then C ((L a).first j) * X 0 + C ((L a).second j)
      else C ((L a).first j) + C ((L a).second j) * X 0),
    Finset.univ.erase a, primeDotAnnihilator (root a).frameSpan, ?_, ?_, ?_⟩
  · have := finrank_primeDotAnnihilator (root a).frameSpan
    have := primeFrameSpan_finrank_le_two (root a)
    omega
  · intro x h
    have he : (if b then (L a).atCoords (x 0) 1 else (L a).atCoords 1 (x 0)) = 0 := by
      funext j
      have hh := congrFun h j
      cases b <;> simpa [LineFrame.atCoords, mul_comm, map_add, map_mul, eval_C, eval_X] using hh
    cases b
    · exact one_ne_zero (hA 1 (x 0) he).1
    · exact one_ne_zero (hA (x 0) 1 he).2
  · intro a' h g w hw
    have ha : a' = a := by simpa using h
    subst a'
    exact primeDotAnnihilator_apply (primeFrameCovector_mem_frameSpan (root a) g) hw

private theorem primeSingleLineChart_point (a : α) (hA : (L a).independent)
    (b : Bool) (x : Fin 1 → K) :
    (primeSingleLineChart L root a hA b).point x =
      if b then (L a).atCoords (x 0) 1 else (L a).atCoords 1 (x 0) := by
  funext j
  change eval x (if b then C ((L a).first j) * X 0 + C ((L a).second j)
      else C ((L a).first j) + C ((L a).second j) * X 0) = _
  cases b <;> simp [LineFrame.atCoords, mul_comm]

/-- A zero-dimensional chart at a crossing of exactly two lines. -/
def primeNodeChart (e : K ≃+* K) (he : ∀ a, (root a).map e.toRingHom = L a)
    (a b : α) (v : Fin 4 → K) (hv : v ≠ 0) (ha : v ∈ (L a).frameSpan)
    (hb : v ∈ (L b).frameSpan) : PrimeSurfaceChart L (fun a => primeFrameCovector (root a)) := by
  classical
  let A := (root a).frameSpan
  let B := (root b).frameSpan
  refine ⟨0, (fun j => C (v j)), (Finset.univ.erase a).erase b,
    primeDotAnnihilator (A ⊔ B), ?_, ?_, ?_⟩
  · have hroot (j : α) (hj : v ∈ (L j).frameSpan) : e.symm ∘ v ∈ (root j).frameSpan := by
      rw [← primeFrameSpan_map_equiv_iff (root j) e v, he]
      exact hj
    have hn : e.symm ∘ v ≠ 0 := by
      intro hz
      apply hv
      funext j
      apply e.symm.injective
      simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun hz j
    have hInf : 0 < Module.finrank K (A ⊓ B : Submodule K (Fin 4 → K)) := by
      let u : (A ⊓ B : Submodule K (Fin 4 → K)) := ⟨e.symm ∘ v, hroot a ha, hroot b hb⟩
      have hu : u ≠ 0 := fun h => hn (congrArg Subtype.val h)
      let _ : Nontrivial (A ⊓ B : Submodule K (Fin 4 → K)) := ⟨⟨u, 0, hu⟩⟩
      exact Module.finrank_pos
    have hd := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hA := primeFrameSpan_finrank_le_two (root a)
    have hB := primeFrameSpan_finrank_le_two (root b)
    have hd' := finrank_primeDotAnnihilator (A ⊔ B)
    change Module.finrank K A ≤ 2 at hA
    change Module.finrank K B ≤ 2 at hB
    omega
  · intro x h
    apply hv
    simpa only [eval_C] using h
  · intro a' h g w hw
    have h' : a' = a ∨ a' = b := by
      by_contra! hne
      exact h (by simp [hne.1, hne.2])
    rcases h' with rfl | rfl
    · exact primeDotAnnihilator_apply
        ((show A ≤ A ⊔ B from le_sup_left) (primeFrameCovector_mem_frameSpan _ g)) hw
    · exact primeDotAnnihilator_apply
        ((show B ≤ A ⊔ B from le_sup_right) (primeFrameCovector_mem_frameSpan _ g)) hw

/-- A pair of different marked lines with a projective crossing. -/
abbrev PrimeNodePair :=
  {ab : α × α // ab.1 ≠ ab.2 ∧
    ∃ v : Fin 4 → K, v ≠ 0 ∧ v ∈ (L ab.1).frameSpan ∧ v ∈ (L ab.2).frameSpan}

def primeNodePoint (ab : PrimeNodePair L) : Fin 4 → K :=
  ab.property.2.choose

omit [Fintype α] in
theorem primeNodePoint_spec (ab : PrimeNodePair L) :
    primeNodePoint L ab ≠ 0 ∧ primeNodePoint L ab ∈ (L ab.val.1).frameSpan ∧
      primeNodePoint L ab ∈ (L ab.val.2).frameSpan :=
  ab.property.2.choose_spec

/-- Four charts off the marked lines, two charts per single-line stratum,
and one constant chart for each crossing. -/
abbrev PrimeChartIndex := Fin 4 ⊕ ((α × Bool) ⊕ PrimeNodePair L)

def primeStratumCharts (e : K ≃+* K) (he : ∀ a, (root a).map e.toRingHom = L a)
    (hA : ∀ a, (L a).independent) :
    PrimeChartIndex L → PrimeSurfaceChart L (fun a => primeFrameCovector (root a))
  | .inl j => primeOffLineChart L root j
  | .inr (.inl ab) => primeSingleLineChart L root ab.1 (hA ab.1) ab.2
  | .inr (.inr ab) => primeNodeChart L root e he ab.val.1 ab.val.2 (primeNodePoint L ab)
    (primeNodePoint_spec L ab).1 (primeNodePoint_spec L ab).2.1 (primeNodePoint_spec L ab).2.2

theorem primeStratumCharts_cover (e : K ≃+* K) (he : ∀ a, (root a).map e.toRingHom = L a)
    (hA : ∀ a, (L a).independent)
    (hDistinct : Function.Injective (fun a => (L a).frameSpan))
    (hTriple : ∀ v : Fin 4 → K, v ≠ 0 → ∀ a b c,
      v ∈ (L a).frameSpan → v ∈ (L b).frameSpan → v ∈ (L c).frameSpan →
        a = b ∨ a = c ∨ b = c)
    (v : Fin 4 → K) (hv : v ≠ 0) :
    let chart := primeStratumCharts L root e he hA
    ∃ (r : PrimeChartIndex L) (x : Fin (chart r).dim → K) (c : K), c ≠ 0 ∧
      v = c • (chart r).point x ∧ ∀ a ∈ (chart r).missed, (chart r).point x ∉ (L a).frameSpan := by
  classical
  let chart := primeStratumCharts L root e he hA
  have finish (r : PrimeChartIndex L) (x : Fin (chart r).dim → K) (c : K)
      (hc : v = c • (chart r).point x) (hmiss : ∀ a ∈ (chart r).missed, v ∉ (L a).frameSpan) :
      ∃ (r : PrimeChartIndex L) (x : Fin (chart r).dim → K) (c : K), c ≠ 0 ∧
        v = c • (chart r).point x ∧ ∀ a ∈ (chart r).missed, (chart r).point x ∉ (L a).frameSpan := by
    have hne : c ≠ 0 := fun h => hv (by simp [hc, h])
    refine ⟨r, x, c, hne, hc, fun a ha hin => hmiss a ha ?_⟩
    rw [hc]
    exact (L a).frameSpan.smul_mem c hin
  by_cases h : ∃ a, v ∈ (L a).frameSpan
  · obtain ⟨a, ha⟩ := h
    by_cases h' : ∃ b, b ≠ a ∧ v ∈ (L b).frameSpan
    · obtain ⟨b, hba, hb⟩ := h'
      let r : PrimeNodePair L := ⟨(a, b), hba.symm, v, hv, ha, hb⟩
      let w := primeNodePoint L r
      have hw : w ≠ 0 ∧ w ∈ (L a).frameSpan ∧ w ∈ (L b).frameSpan :=
        primeNodePoint_spec L r
      have hn := frameSpan_no_le (hA a) (hA b) (fun heq => hba (hDistinct heq))
      obtain ⟨c, hc⟩ := LineFrame.common_frameSpan_map_eq_smul (hA a) hw.1 hw.2.1 hw.2.2 hn
        (RingHom.id K) ((L a).mem_frameSpan_iff v |>.mp ha) ((L b).mem_frameSpan_iff v |>.mp hb)
      let x : Fin 0 → K := fun _ => 0
      refine finish (.inr (.inr r)) x c ?_ ?_
      · have hx : (chart (.inr (.inr r))).point x = w := by
          funext j
          change eval x (C (w j)) = w j
          exact eval_C _
        rw [hx]
        exact hc
      · intro t ht htV
        have ht' : t ≠ a ∧ t ≠ b := by
          simpa [chart, primeStratumCharts, primeNodeChart, r, and_comm] using ht
        exact (hTriple v hv a b t ha hb htV).elim hba.symm
          (fun h => h.elim (fun h => ht'.1 h.symm) fun h => ht'.2 h.symm)
    · have hmiss (b : Bool) : ∀ c ∈ (chart (.inr (.inl (a, b)))).missed,
          v ∉ (L c).frameSpan := by
        intro c hc hcv
        exact h' ⟨c, by simpa [chart, primeStratumCharts, primeSingleLineChart] using hc, hcv⟩
      obtain ⟨s, t, hst⟩ := (L a).mem_frameSpan_iff v |>.mp ha
      by_cases hs : s = 0
      · have ht : t ≠ 0 := fun h => hv (by simpa [LineFrame.atCoords, hs, h] using hst.symm)
        let x : Fin 1 → K := fun _ => 0
        refine finish (.inr (.inl (a, true))) x t ?_ (hmiss true)
        change v = t • (primeSingleLineChart L root a (hA a) true).point x
        rw [← hst, primeSingleLineChart_point]
        simp [LineFrame.atCoords, hs, x]
      · let x : Fin 1 → K := fun _ => s⁻¹ * t
        refine finish (.inr (.inl (a, false))) x s ?_ (hmiss false)
        change v = s • (primeSingleLineChart L root a (hA a) false).point x
        rw [← hst, primeSingleLineChart_point]
        simp [LineFrame.atCoords, x, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hs]
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    let x : Fin 3 → K := fun i => (v j)⁻¹ * v (j.succAbove i)
    refine finish (.inl j) x (v j) ?_ ?_
    · change v = v j • (primeOffLineChart L root j).point x
      rw [primeOffLineChart_point]
      funext i
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩ <;>
        simp [x, ← mul_assoc, mul_inv_cancel₀ hj]
    · exact fun a _ ha => h ⟨a, ha⟩

end Charts

end HartshorneC
