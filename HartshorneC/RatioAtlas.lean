module

public import HartshorneC.RatioCover
public import HartshorneC.IncidenceCartierTransverse

/-! Initial data for the induction on a flat lift of the marked surface. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Divisors

namespace HartshorneC.Ratios

variable {S T : Scheme.{0}} {g : S ⟶ T} {L : T.Modules} {U V : T.Opens}
    {I J : S.IdealSheafData} {e : (Scheme.Modules.pullback g).obj L ≅ ratioModule I J}

theorem Chart.overlap (C : Chart I J e U) (D : Chart I J e V)
    (a : Γ(T,U ⊓ V)) (ha : a • resL (L := L) inf_le_right D.s.val =
      resL (L := L) inf_le_left C.s.val) :
    let W := U ⊓ V
    ∃ v : Γ(S,g ⁻¹ᵁ W), IsUnit v ∧
      v * red g W a * restrict (g.preimage_mono inf_le_left) C.left.equation =
        restrict (g.preimage_mono inf_le_right) D.left.equation ∧
      v * restrict (g.preimage_mono inf_le_left) C.right.equation =
        restrict (g.preimage_mono inf_le_right) D.right.equation := by
  intro W
  apply C.left.difference_transition C.right D.left D.right
  have he := congrArg (lower e W) ha
  erw [lower_smul, lower_res, lower_res, C.specializes, D.specializes] at he
  exact he

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} {r : ℕ} {p : T ⟶ Spec (.of (Trunc π (2*r+1)))} {p₀ : S ⟶ Spec (.of K)}
    {ρ : R →+* K}

set_option maxHeartbeats 600000 in
theorem atlas_of_ratio [IsClosedImmersion g] [IsAffineHom (pullback.diagonal (terminal.from T))] [Flat p]
    [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property L]
    (hI : IsEffectiveCartierDivisor I) (hJ : IsEffectiveCartierDivisor J)
    (e : (Scheme.Modules.pullback g).obj L ≅ ratioModule I J)
    (hπ : Irreducible π) (hs : Function.Surjective ρ) (hr : ρ π = 0)
    (h : IsPullback g p₀ p (Spec.map (CommRingCat.ofHom (truncRed ρ hr (Nat.succ_pos (2*r))))))
    (reg : ∀ (U : S.affineOpens) {x y : Γ(S,U.val)},
      I.ideal U = Ideal.span {x} → J.ideal U = Ideal.span {y} → ∀ s, x ∣ y*s → x ∣ s) :
    ∃ (V : S → T.Opens) (hV : ∀ i, IsAffineOpen (V i)) (H : Atlas g V r),
      (∀ U, H.t U = truncChartParameter p U) ∧
      (∀ i, I.ideal ⟨g ⁻¹ᵁ V i, (hV i).preimage g⟩ = Ideal.span {H.x₀ i}) ∧
      (∀ i, J.ideal ⟨g ⁻¹ᵁ V i, (hV i).preimage g⟩ = Ideal.span {H.y₀ i}) ∧
      Nonempty (Stage H 1) := by
  choose V hx hC using chart_at hI hJ e hπ hs hr h
  let C := fun i => (hC i).some
  have hV := fun i => (C i).affine
  have hc : ⊤ ≤ iSup (part g V) := by
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  have transition (i j : S) : ∃ a : Γ(T, V i ⊓ V j), IsUnit a ∧
      a • resL (L := L) inf_le_right (C j).s.val = resL (L := L) inf_le_left (C i).s.val :=
    unit_between (narrow (show V i ⊓ V j ≤ V j from inf_le_right) (C j).s)
      (narrow inf_le_left (C i).s)
  choose a ha he using transition
  choose v hv hl hr' using fun i j => (C i).overlap (C j) (a i j) (he i j)
  let t := truncChartParameter p
  have hk (U : T.Opens) (hU : IsAffineOpen U) : RingHom.ker (red g U) = Ideal.span {t U} :=
    affine_fibre_kernel _ _ (truncRed_surjective hs hr _) (truncRed_ker hs hπ hr _) h U hU
  have onto := fun i j => g.app_surjective _ ((hV i).inf (hV j))
  let H : Atlas g V r := {
    cover := hc
    t := t
    t_res := fun h => fibreScalar_restrict p (homOfLE h) _
    zero := parameter_zero hr h
    nil := parameter_nil p
    onto := fun i => g.app_surjective (V i) (hV i)
    ker := fun i => hk _ (hV i)
    ker₂ := fun i j => hk _ ((hV i).inf (hV j))
    cancel := fun i j k => parameter_cancel hπ hr h _ (((hV i).inf (hV j)).inf (hV k))
    e := a
    e_unit := ha
    e_trans := by
      intro i j k U
      let h₁ : U ≤ V i ⊓ V j := inf_le_left
      let h₂ : U ≤ V j ⊓ V k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      let h₃ : U ≤ V i ⊓ V k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      exact triple (C i).s (C j).s (C k).s (h₁.trans inf_le_left) (h₁.trans inf_le_right)
        inf_le_right _ _ _ (restrict_transition _ _ _ (he i j) h₁)
          (restrict_transition _ _ _ (he j k) h₂) (restrict_transition _ _ _ (he i k) h₃)
    W := fun i j => v i j ^ 2 * red g _ (a i j)
    x₀ := fun i => (C i).left.equation
    y₀ := fun i => (C i).right.equation
    regular := fun i _ l => ⟨(C i).left.regular_on l, (C i).right.regular_on l⟩
    transverse := by
      intro i j U x y hx hy
      have hU := (hV i).inf (hV j)
      have hS := hU.preimage g
      apply transverse_of_reduction (ρ := red g U) (onto i j) (hk U hU)
      · rw [hx]
        exact (C j).left.regular_on inf_le_right
      · rw [hx,hy]
        exact reg ⟨_,hS⟩ ((C j).left.span_on inf_le_right hS) ((C j).right.span_on inf_le_right hS)
  }
  exact ⟨V,hV,H,fun _ => rfl,fun i => (C i).left.span_eq,fun i => (C i).right.span_eq,
    H.initial onto fun i j => ⟨v i j, hv i j, hl i j, hr' i j, rfl⟩⟩

end HartshorneC.Ratios
