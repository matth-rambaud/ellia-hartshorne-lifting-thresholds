module

public import HartshorneC.RatioCharts
public import HartshorneC.PinchGlueTrunc
public import HartshorneC.DivisorFibreBase

/-! Initial precision and the scalar data for an affine cover
of a flat lift over a truncated DVR. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.BaseAdicFiltration

namespace HartshorneC.Ratios

theorem unit_of_reduction {A B : Type*} [CommRing A] [CommRing B]
    {ρ : A →+* B} (hs : Function.Surjective ρ) {t : A} (hk : RingHom.ker ρ = Ideal.span {t})
    (hn : IsNilpotent t) {a : A} (ha : IsUnit (ρ a)) : IsUnit a := by
  obtain ⟨b,hb⟩ := hs (↑ha.unit⁻¹)
  have he : a*b-1 ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, hb, ha.mul_val_inv, sub_self]
  rw [hk, Ideal.mem_span_singleton] at he
  obtain ⟨c,hc⟩ := he
  have hz : IsNilpotent (t*c) := by
    obtain ⟨n,h⟩ := hn
    exact ⟨n, by rw [mul_pow, h, zero_mul]⟩
  have h := hz.isUnit_one_add
  rw [← hc, add_sub_cancel] at h
  exact isUnit_of_mul_isUnit_left h

theorem transverse_of_reduction {A B : Type*} [CommRing A] [CommRing B]
    {ρ : A →+* B} (hs : Function.Surjective ρ) {t : A} (hk : RingHom.ker ρ = Ideal.span {t})
    (x y : A) (hx : IsLeftRegular (ρ x)) (hxy : ∀ r, ρ x ∣ ρ y*r → ρ x ∣ r) :
    Transverse t x y := by
  have hz : ρ t = 0 := RingHom.mem_ker.mp (hk ▸ Ideal.mem_span_singleton_self t)
  constructor
  · intro r hr
    rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker, map_mul] at hr
    rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
    exact hx (hr.trans (mul_zero _).symm)
  · intro r hr
    obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hr
    have hu : ρ x ∣ ρ y * ρ r := by
      refine ⟨ρ a, ?_⟩
      have h := congrArg ρ he
      simp only [map_add, map_mul, hz, mul_zero, add_zero] at h
      linear_combination -h
    obtain ⟨q,hq⟩ := hxy _ hu
    obtain ⟨s,rfl⟩ := hs q
    have ht : t ∣ r-x*s := by
      rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker, map_sub, map_mul, hq, sub_self]
    obtain ⟨v,hv⟩ := ht
    exact Ideal.mem_span_pair.mpr ⟨s,v,by linear_combination -hv⟩

variable {S T : Scheme} {J : Type} {g : S ⟶ T} {V : J → T.Opens} {r : ℕ}

theorem Atlas.initial (H : Atlas g V r)
    (onto : ∀ i j, Function.Surjective (red g (V i ⊓ V j)))
    (comp : ∀ i j, let U := V i ⊓ V j
      ∃ v : Γ(S,g ⁻¹ᵁ U), IsUnit v ∧
        v * red g U (H.e i j) * restrict (g.preimage_mono inf_le_left) (H.x₀ i) =
          restrict (g.preimage_mono inf_le_right) (H.x₀ j) ∧
        v * restrict (g.preimage_mono inf_le_left) (H.y₀ i) =
          restrict (g.preimage_mono inf_le_right) (H.y₀ j) ∧
        v^2 * red g U (H.e i j) = H.W i j) :
    Nonempty (Stage H 1) := by
  choose x hx using fun i => H.onto i (H.x₀ i)
  choose y hy using fun i => H.onto i (H.y₀ i)
  choose u hu hux huy hw using comp
  choose v hv using fun i j => onto i j (u i j)
  have ht (i j : J) : let U := V i ⊓ V j
      ∃ a b, Change (H.t U ^ 1) (H.e i j) (v i j)
        (restrict inf_le_left (x i)) (restrict inf_le_left (y i))
        (restrict inf_le_right (x j)) (restrict inf_le_right (y j)) a b := by
    intro U
    have ha : H.t U ∣ v i j * H.e i j * restrict inf_le_left (x i) -
        restrict inf_le_right (x j) := by
      rw [← Ideal.mem_span_singleton, ← H.ker₂, RingHom.mem_ker, map_sub, sub_eq_zero,
        map_mul, map_mul, hv, ← restrict_red, ← restrict_red, hx, hx, hux]
    have hb : H.t U ∣ v i j * restrict inf_le_left (y i) - restrict inf_le_right (y j) := by
      rw [← Ideal.mem_span_singleton, ← H.ker₂, RingHom.mem_ker, map_sub, sub_eq_zero,
        map_mul, hv, ← restrict_red, ← restrict_red, hy, hy, huy]
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    rw [pow_one]
    exact ⟨a,b,unit_of_reduction (onto i j) (H.ker₂ i j) (H.nil U) ((hv i j).symm ▸ hu i j),
      sub_eq_iff_eq_add'.mp ha, sub_eq_iff_eq_add'.mp hb⟩
  choose a b hc using ht
  exact ⟨⟨x,y,hx,hy,v,a,b,hc,fun i j => by rw [map_mul, map_pow, hv, hw]⟩⟩

variable {R K : Type} [CommRing R] [Field K]
    {π : R} {p : T ⟶ Spec (.of (Trunc π (2*r+1)))} {p₀ : S ⟶ Spec (.of K)}
    {ρ : R →+* K}

theorem parameter_zero (hr : ρ π = 0)
    (h : IsPullback g p₀ p (Spec.map (CommRingCat.ofHom (truncRed ρ hr (Nat.succ_pos (2*r))))))
    (U : T.Opens) : red g U (truncChartParameter p U) = 0 := by
  change (g.app U) (fibreScalar p U _) = _
  rw [fibreScalar_pullback _ h, truncRed_map, hr, map_zero]

theorem parameter_nil (p : T ⟶ Spec (.of (Trunc π (2*r+1)))) (U : T.Opens) :
    IsNilpotent (truncChartParameter p U) := by
  refine ⟨2*r+1, ?_⟩
  change fibreScalar p U (truncMap π (2*r+1) π) ^ (2*r+1) = _
  rw [← map_pow, ← map_pow]
  exact (congrArg (fibreScalar p U)
    (show truncMap π (2*r+1) (π^(2*r+1)) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))).trans (map_zero _)

theorem parameter_cancel [IsDomain R] [Flat p] (hπ : Irreducible π) (hr : ρ π = 0)
    (h : IsPullback g p₀ p (Spec.map (CommRingCat.ofHom (truncRed ρ hr (Nat.succ_pos (2*r))))))
    (U : T.Opens) (hU : IsAffineOpen U) (l : ℕ) (hl : l ≤ 2*r) (a : Γ(T,U))
    (ha : truncChartParameter p U ^ l * a = 0) : red g U a = 0 := by
  let := sectionsAlgebra p U
  have : Module.Flat (Trunc π (2*r+1)) Γ(T,U) := flat_sections_of_flat p ⟨U,hU⟩
  apply cancel_over_flat_trunc (n := 2*r+1) hπ.ne_zero (red g U) l (by omega) _ a ha
  change red g U (truncChartParameter p U) ^ (2*r+1-l) = _
  rw [parameter_zero hr h, zero_pow (by omega)]

end HartshorneC.Ratios
