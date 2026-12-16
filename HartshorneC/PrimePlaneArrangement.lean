module

public import HartshorneC.IncidenceInterpolationConfiguration
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.LinearCombination

/-! The two families of labelled lines used to realize the finite-plane incidence. -/

@[expose] public section

namespace HartshorneC.PrimePlane

open LineFrame

/-- The field with `p³` elements. -/
abbrev CubicField (p : ℕ) [Fact p.Prime] := GaloisField p 3

/-- The geometric series `1 + p + p²`. -/
def normExponent (p : ℕ) : ℕ := p ^ 2 + p + 1

/-- The elements of norm one when `K` is the cubic field. -/
abbrev NormOne (p : ℕ) (K : Type*) [Field K] := {t : K // t ^ normExponent p = 1}

variable {p : ℕ} {K L : Type} [Field K] [Field L]

theorem NormOne.ne_zero (t : NormOne p K) : (t : K) ≠ 0 := by
  intro ht
  have hpos : normExponent p ≠ 0 := by simp [normExponent]
  exact zero_ne_one ((zero_pow hpos).symm.trans (ht ▸ t.property))

/-- The second endpoint coordinate of the join. -/
def endpoint (t : NormOne p K) : K := (t : K) ^ (p + 1)

theorem endpoint_ne_zero (t : NormOne p K) : endpoint t ≠ 0 :=
  pow_ne_zero _ t.ne_zero

theorem endpoint_injective : Function.Injective (endpoint (p := p) (K := K)) := by
  have hprod (t : NormOne p K) : endpoint t ^ p * (t : K) = 1 := by
    rw [endpoint, ← pow_mul, ← pow_succ]
    convert t.property using 2
    simp only [normExponent]
    ring
  intro t u e
  apply Subtype.ext
  apply mul_left_cancel₀ (pow_ne_zero p (endpoint_ne_zero t))
  rw [hprod t, e, hprod u]

/-- Transport a norm-one element along a field homomorphism. -/
def NormOne.map (f : K →+* L) (t : NormOne p K) : NormOne p L :=
  ⟨f t, by rw [← map_pow, t.property, map_one]⟩

@[simp] theorem NormOne.coe_map (f : K →+* L) (t : NormOne p K) :
    ((t.map f : NormOne p L) : L) = f t := rfl

theorem NormOne.map_injective (f : K →+* L) :
    Function.Injective (NormOne.map (p := p) f) :=
  fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))

/-- Every field automorphism permutes the norm-one indices. -/
def NormOne.equiv (f : K ≃+* L) : NormOne p K ≃ NormOne p L where
  toFun := NormOne.map f.toRingHom
  invFun := NormOne.map f.symm.toRingHom
  left_inv t := by apply Subtype.ext; exact f.symm_apply_apply t
  right_inv t := by apply Subtype.ext; exact f.apply_symm_apply t

@[simp] theorem endpoint_map (f : K →+* L) (t : NormOne p K) :
    endpoint (t.map f) = f (endpoint t) := by simp [endpoint]

abbrev LeftLabel (p : ℕ) (K : Type*) [Field K] := Option (NormOne p K)
abbrev RightLabel (p : ℕ) (K : Type*) [Field K] := Bool ⊕ NormOne p K
abbrev Label (p : ℕ) (K : Type*) [Field K] := LeftLabel p K ⊕ RightLabel p K

/-- Joins of the two coordinate axes, including the distinguished join at infinity. -/
def leftLine : LeftLabel p K → LineFrame K
  | none => star
  | some t => join t (endpoint t)

/-- The two axes and the graphs with triangular matrix `[[-u,-1],[0,u^(p+1)]]`. -/
def rightLine : RightLabel p K → LineFrame K
  | .inl false => axisU
  | .inl true => axisV
  | .inr u => graph (-(u : K)) (-1) 0 (endpoint u)

def line : Label p K → LineFrame K := Sum.elim leftLine rightLine

theorem left_skew : Pairwise (fun i j : LeftLabel p K => skew (leftLine i) (leftLine j)) := by
  rintro (_|t) (_|u) h
  · exact (h rfl).elim
  · exact skew_star_join _ _
  · exact (skew_star_join _ _).symm
  · have htu : t ≠ u := fun htu => h (congrArg some htu)
    exact skew_join ((sub_ne_zero.mpr ((Subtype.coe_injective (p := fun v : K =>
      v ^ normExponent p = 1)).ne htu)).isUnit)
      ((sub_ne_zero.mpr (endpoint_injective.ne htu)).isUnit)

theorem right_skew : Pairwise (fun i j : RightLabel p K => skew (rightLine i) (rightLine j)) := by
  have h₀ (u : NormOne p K) : IsUnit (-(u : K)) := (neg_ne_zero.mpr u.ne_zero).isUnit
  have h₁ (u : NormOne p K) : IsUnit (endpoint u) := (endpoint_ne_zero u).isUnit
  rintro (a|t) (b|u) h
  · cases a <;> cases b
    · exact (h rfl).elim
    · exact skew_axes
    · exact skew_axes.symm
    · exact (h rfl).elim
  · cases a
    · exact (skew_graph_axisU (h₀ u) (h₁ u)).symm
    · exact (skew_graph_axisV _ _ _ _).symm
  · cases b
    · exact skew_graph_axisU (h₀ t) (h₁ t)
    · exact skew_graph_axisV _ _ _ _
  · have htu : t ≠ u := fun htu => h (congrArg Sum.inr htu)
    have hc : -(t : K) ≠ -(u : K) := fun hc => htu (Subtype.ext (neg_injective hc))
    exact skew_graph (sub_ne_zero.mpr hc).isUnit
      (sub_ne_zero.mpr (endpoint_injective.ne htu)).isUnit

/-- Every element of both families is a two-dimensional vector frame. -/
theorem line_independent (i : Label p K) : (line i).independent := by
  rcases i with (_ | t) | (b | u)
  · exact independent_star
  · exact independent_join _ _
  · cases b
    · intro s t h
      exact ⟨by simpa [line, rightLine, atCoords, axisU] using congrFun h 0,
        by simpa [line, rightLine, atCoords, axisU] using congrFun h 1⟩
    · intro s t h
      exact ⟨by simpa [line, rightLine, atCoords, axisV] using congrFun h 2,
        by simpa [line, rightLine, atCoords, axisV] using congrFun h 3⟩
  · exact independent_graph _ _ _ _

def edge : LeftLabel p K → RightLabel p K → Prop
  | none, _ => True
  | some _, .inl _ => True
  | some t, .inr u => 1 + (u : K) * (t : K) + endpoint u * endpoint t = 0

/-- The crossings of the two families are exactly the trace equation,
together with the crossings through the axes and the distinguished join. -/
theorem crosses_iff_edge (i : LeftLabel p K) (j : RightLabel p K) :
    crosses (leftLine i) (rightLine j) ↔ edge i j := by
  rcases i with _|t <;> rcases j with b|u
  · cases b
    · exact iff_true_intro star_axes.1
    · exact iff_true_intro star_axes.2
  · exact iff_true_intro ((star_crosses_graph_iff _ _ _ _).mpr rfl)
  · cases b
    · exact iff_true_intro (join_axes _ _).1
    · exact iff_true_intro (join_axes _ _).2
  · rw [leftLine, rightLine, join_crosses_graph_iff, edge]
    constructor <;> intro h <;> linear_combination h

private theorem eq_zero_of_mem_two_skew {A B : LineFrame K} (h : skew A B)
    {z : Fin 4 → K} (ha : z ∈ A.frameSpan) (hb : z ∈ B.frameSpan) : z = 0 := by
  obtain ⟨s, t, hs⟩ := (A.mem_frameSpan_iff z).mp ha
  obtain ⟨u, v, hu⟩ := (B.mem_frameSpan_iff z).mp hb
  obtain ⟨rfl, rfl, _, _⟩ := h s t u v (hs.trans hu.symm)
  simpa [atCoords] using hs.symm

/-- Three distinct labels have no common nonzero vector, so there is no
triple point in the union. -/
theorem no_triple {a b c : Label p K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {z : Fin 4 → K} (ha : z ∈ (line a).frameSpan) (hb : z ∈ (line b).frameSpan)
    (hc : z ∈ (line c).frameSpan) : z = 0 := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · exact eq_zero_of_mem_two_skew (left_skew (fun e => hab (congrArg Sum.inl e))) ha hb
  · exact eq_zero_of_mem_two_skew (left_skew (fun e => hab (congrArg Sum.inl e))) ha hb
  · exact eq_zero_of_mem_two_skew (left_skew (fun e => hac (congrArg Sum.inl e))) ha hc
  · exact eq_zero_of_mem_two_skew (right_skew (fun e => hbc (congrArg Sum.inr e))) hb hc
  · exact eq_zero_of_mem_two_skew (left_skew (fun e => hbc (congrArg Sum.inl e))) hb hc
  · exact eq_zero_of_mem_two_skew (right_skew (fun e => hac (congrArg Sum.inr e))) ha hc
  · exact eq_zero_of_mem_two_skew (right_skew (fun e => hab (congrArg Sum.inr e))) ha hb
  · exact eq_zero_of_mem_two_skew (right_skew (fun e => hab (congrArg Sum.inr e))) ha hb

private theorem first_ne_zero {A : LineFrame K} (h : A.independent) : A.first ≠ 0 :=
  fun hz => one_ne_zero (h 1 0 (by simpa [atCoords] using hz)).1

private theorem second_ne_zero {A : LineFrame K} (h : A.independent) : A.second ≠ 0 :=
  fun hz => one_ne_zero (h 0 1 (by simpa [atCoords] using hz)).2

private theorem left_first_mem_axisU (a : LeftLabel p K) :
    (leftLine a).first ∈ (axisU (R := K)).frameSpan := by
  apply (axisU.mem_frameSpan_iff _).mpr
  cases a with
  | none => exact ⟨1, 0, by simp [atCoords, axisU, leftLine, LineFrame.star]⟩
  | some t =>
    refine ⟨t, 1, ?_⟩
    funext j
    fin_cases j <;> simp [atCoords, axisU, leftLine, join]

private theorem left_second_mem_axisV (a : LeftLabel p K) :
    (leftLine a).second ∈ (axisV (R := K)).frameSpan := by
  apply (axisV.mem_frameSpan_iff _).mpr
  cases a with
  | none => exact ⟨1, 0, by simp [atCoords, axisV, leftLine, LineFrame.star]⟩
  | some t =>
    refine ⟨endpoint t, 1, ?_⟩
    funext j
    fin_cases j <;> simp [atCoords, axisV, leftLine, join]

private theorem left_ne_right_frameSpan (a : LeftLabel p K) (b : RightLabel p K) :
    (leftLine a).frameSpan ≠ (rightLine b).frameSpan := by
  intro h
  have hfirst : (leftLine a).first ∈ (rightLine b).frameSpan :=
    h ▸ (leftLine a).first_mem_frameSpan
  have hsecond : (leftLine a).second ∈ (rightLine b).frameSpan :=
    h ▸ (leftLine a).second_mem_frameSpan
  rcases b with (_ | u)
  · rename_i b
    cases b
    · exact second_ne_zero (line_independent (.inl a))
        (eq_zero_of_mem_two_skew skew_axes hsecond (left_second_mem_axisV a))
    · exact first_ne_zero (line_independent (.inl a))
        (eq_zero_of_mem_two_skew skew_axes (left_first_mem_axisU a) hfirst)
  · exact second_ne_zero (line_independent (.inl a))
      (eq_zero_of_mem_two_skew (skew_graph_axisV _ _ _ _) hsecond (left_second_mem_axisV a))

/-- Every label gives a different projective line, including across the two families. -/
theorem line_frameSpan_injective :
    Function.Injective (fun i : Label p K => (line i).frameSpan) := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · by_contra hn
    change (leftLine a).frameSpan = (leftLine b).frameSpan at h
    have hab : a ≠ b := fun he => hn (congrArg Sum.inl he)
    have hmem := (leftLine a).first_mem_frameSpan
    exact first_ne_zero (line_independent (.inl a))
      (eq_zero_of_mem_two_skew (left_skew hab) hmem (h ▸ hmem))
  · exact (left_ne_right_frameSpan a b h).elim
  · exact (left_ne_right_frameSpan b a h.symm).elim
  · by_contra hn
    change (rightLine a).frameSpan = (rightLine b).frameSpan at h
    have hab : a ≠ b := fun he => hn (congrArg Sum.inr he)
    have hmem := (rightLine a).first_mem_frameSpan
    exact first_ne_zero (line_independent (.inr a))
      (eq_zero_of_mem_two_skew (right_skew hab) hmem (h ▸ hmem))

/-- A field extension preserves all labels, in their original families. -/
def labelEmbedding (f : K →+* L) : Label p K ↪ Label p L :=
  let e : NormOne p K ↪ NormOne p L := ⟨NormOne.map f, NormOne.map_injective f⟩
  Function.Embedding.sumMap e.optionMap (Function.Embedding.sumMap (Function.Embedding.refl _) e)

theorem line_map (f : K →+* L) (i : Label p K) :
    (line i).map f = line (labelEmbedding f i) := by
  rcases i with (_ | t) | (b | u)
  · exact map_star _
  · change (join (t : K) (endpoint t)).map f = join (f t) (endpoint (t.map f))
    rw [map_join, endpoint_map]
  · cases b
    · exact map_axisU _
    · exact map_axisV _
  · change (graph (-(u : K)) (-1) 0 (endpoint u)).map f =
      graph (-(f u)) (-1) 0 (endpoint (u.map f))
    simp

theorem line_map_independent (f : K →+* L) (i : Label p K) : ((line i).map f).independent := by
  rw [line_map]
  exact line_independent _

theorem line_map_frameSpan_injective (f : K →+* L) :
    Function.Injective (fun i : Label p K => ((line i).map f).frameSpan) := by
  intro i j h
  apply (labelEmbedding f).injective
  apply line_frameSpan_injective
  simpa only [line_map] using h

/-- The absence of triple points persists over every extension field. -/
theorem no_triple_map (f : K →+* L) {a b c : Label p K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {z : Fin 4 → L} (ha : z ∈ ((line a).map f).frameSpan)
    (hb : z ∈ ((line b).map f).frameSpan) (hc : z ∈ ((line c).map f).frameSpan) :
    z = 0 := by
  simp only [line_map] at ha hb hc
  exact no_triple ((labelEmbedding f).injective.ne hab) ((labelEmbedding f).injective.ne hac)
    ((labelEmbedding f).injective.ne hbc) ha hb hc

/-- An automorphism permutes the labels within their original families. -/
def labelEquiv (f : K ≃+* L) : Label p K ≃ Label p L :=
  Equiv.sumCongr (Equiv.optionCongr (NormOne.equiv f))
    (Equiv.sumCongr (Equiv.refl Bool) (NormOne.equiv f))

theorem line_map_equiv (f : K ≃+* L) (i : Label p K) :
    (line i).map f.toRingHom = line (labelEquiv f i) :=
  line_map f.toRingHom i

/-- Frobenius acts on each family by (t mapsto t^p). -/
theorem line_map_frobenius [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (i : Label p K) :
    (line i).map (frobenius K p) = line (labelEquiv (frobeniusEquiv K p) i) :=
  line_map_equiv (frobeniusEquiv K p) i

#print axioms endpoint_injective
#print axioms left_skew
#print axioms right_skew
#print axioms crosses_iff_edge
#print axioms no_triple
#print axioms line_frameSpan_injective
#print axioms no_triple_map
#print axioms line_map_frobenius

end HartshorneC.PrimePlane
