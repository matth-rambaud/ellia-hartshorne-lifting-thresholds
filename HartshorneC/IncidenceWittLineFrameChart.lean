module

public import HartshorneC.IncidenceWittFrobeniusChart
public import HartshorneC.IncidenceWittLineFrame
public import HartshorneC.DivisorWittChartDifferentials
public import HartshorneC.WittCoverProjective

/-! Ambient affine charts with a compatible lifted line frame, an étale
parameter, and a unit derivative of a projective ratio. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Stacks.Thickenings
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {C Y : Scheme.{u}} {i : C ⟶ Y} {j : C ⟶ wittProjectiveSpace k}

local notation "T" => wittProjectiveSpace (FirstWitt k)
local notation "ρ" => wittProjectiveMap (wittTwoReduction k)
local notation "e" => j ≫ ρ
local notation "p" => j ≫ wittProjectiveStructure k
local notation "Ω" => Scheme.Hom.relativeDifferentials p

/-- Around a point of the special fibre, an ambient affine chart can lie
inside a specified lifted open and one standard projective chart. An
étale parameter on its fibre normalizes a differential frame in which
the derivative of another coordinate ratio is a unit. -/
theorem exists_ambient_parameter_chart_with_unit_ratio
    [IsClosedImmersion j] [SmoothOfRelativeDimension 1 (j ≫ wittProjectiveStructure k)]
    (hi : IsThickening i) {O : Y.Opens} {x : C} (hO : i x ∈ O) :
    ∃ (A : (T).affineOpens) (pivot second : Fin 4),
      e x ∈ A.val ∧ A.val ≤ wittCoordinateOpen (FirstWitt k) pivot ∧
      liftedSourceOpen e hi A.val ≤ O ∧ pivot ≠ second ∧
      let V := i ⁻¹ᵁ liftedSourceOpen e hi A.val
      ∃ (hV : V ≤ j ⁻¹ᵁ wittCoordinateOpen k pivot),
        let : Algebra k Γ(C, V) := parameterChartAlgebra p V
        ∃ (g : Polynomial k →ₐ[k] Γ(C, V))
          (E : Γ(Ω, V) ≃ₗ[Γ(C, V)] Γ(C, V)),
          g.Etale ∧ differentialCoefficient p E (g Polynomial.X) = 1 ∧
          (∀ a : Γ(C, V), ∃ b c : Γ(C, V), a = b ^ 2 + g Polynomial.X * c ^ 2) ∧
          IsUnit (differentialCoefficient p E (pullbackRatio j pivot hV second)) := by
  obtain ⟨pivot, hx⟩ := exists_mem_basicOpen_X (FirstWitt k) 3 (e x)
  let : Smooth (j ≫ wittProjectiveStructure k) := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨A, hxA, hApivot, hAO, g, hg⟩ :=
    exists_ambient_affine_etale_parameter_in_lifted_open e hi p hx hO
  let W := e ⁻¹ᵁ A.val
  have hW : IsAffineOpen W := A.property.preimage e
  have hWle : W ≤ j ⁻¹ᵁ wittCoordinateOpen k pivot := by
    refine ((e).preimage_mono hApivot).trans ?_
    rw [Scheme.Hom.comp_preimage, wittProjectiveMap_preimage_coordinateOpen]
  obtain ⟨E, hDz, -⟩ := exists_etale_parameter_frame_and_squares p hW g hg
  obtain ⟨second, hne, hsecond⟩ := exists_basicOpen_ratio_derivative pivot j hW hWle E x hxA
  let r := differentialCoefficient p E (pullbackRatio j pivot hWle second)
  obtain ⟨s, hs⟩ := (e).app_surjective A.val A.property r
  let B : (T).affineOpens := ⟨(T).basicOpen s, A.property.basicOpen s⟩
  let V := e ⁻¹ᵁ B.val
  have hVeq : V = C.basicOpen r := by
    change e ⁻¹ᵁ (T).basicOpen s = C.basicOpen r
    rw [Scheme.preimage_basicOpen, hs]
  have hBA : B.val ≤ A.val := (T).basicOpen_le s
  have hVW : V ≤ W := (e).preimage_mono hBA
  have hV : IsAffineOpen V := B.property.preimage e
  have hxV : x ∈ V := hVeq.symm ▸ hsecond
  let g' := restrictEtaleParameter p hVW g
  have hg' := restrictEtaleParameter_etale p hW hV hVW g hg
  obtain ⟨E', hDz', hsq⟩ := exists_etale_parameter_frame_and_squares p hV g' hg'
  have hu : IsUnit (differentialCoefficient p E' (pullbackRatio j pivot (hVW.trans hWle) second)) := by
    have hratio : pullbackRatio j pivot (hVW.trans hWle) second =
        restrictFunction hVW (pullbackRatio j pivot hWle second) :=
      (congrArg (fun m : Γ(wittProjectiveSpace k, wittCoordinateOpen k pivot) ⟶ Γ(C, V) =>
        m (chartFracSection k 3 pivot second))
        (Scheme.Hom.appLE_map j hWle (homOfLE hVW).op)).symm
    rw [hratio, differentialCoefficient_restrict p hVW E E' (g Polynomial.X) hDz
      (by simpa only [g', restrictEtaleParameter_X] using hDz')]
    change IsUnit (restrictFunction hVW r)
    have hunit (V' : C.Opens) (hV'eq : V' = C.basicOpen r) (h' : V' ≤ W) :
        IsUnit (restrictFunction h' r) := by
      subst V'
      exact C.toRingedSpace.isUnit_res_basicOpen r
    exact hunit V hVeq hVW
  refine ⟨B, pivot, second, hxV, hBA.trans hApivot,
    (liftedSourceOpen_mono e hi hBA).trans hAO, hne.symm, ?_⟩
  have hdata (V' : C.Opens) (hV' : V' = V) :
      ∃ (hVle : V' ≤ j ⁻¹ᵁ wittCoordinateOpen k pivot),
        let : Algebra k Γ(C, V') := parameterChartAlgebra p V'
        ∃ (g' : Polynomial k →ₐ[k] Γ(C, V'))
          (E' : Γ(Ω, V') ≃ₗ[Γ(C, V')] Γ(C, V')),
          g'.Etale ∧ differentialCoefficient p E' (g' Polynomial.X) = 1 ∧
          (∀ a : Γ(C, V'), ∃ b c : Γ(C, V'), a = b ^ 2 + g' Polynomial.X * c ^ 2) ∧
          IsUnit (differentialCoefficient p E' (pullbackRatio j pivot hVle second)) := by
    subst V'
    exact ⟨hVW.trans hWle, g', E', hg', hDz', hsq, hu⟩
  exact hdata _ (preimage_liftedSourceOpen e hi B.val)

#print axioms exists_ambient_parameter_chart_with_unit_ratio

end HartshorneC.WittCurve
