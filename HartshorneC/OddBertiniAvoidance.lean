module

public import HartshorneC.OddBertiniCriterion

/-! Transport incidence conditions on the universal divisor to its rational members. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem atPoint {X Y : Scheme} {a b : X ⟶ Y} (h : a = b) (y : X) : a y = b y := by rw [h]

theorem member_incidence (D : FamilyDivisors.{0,0}) (c : Fin (Module.finrank D.k D.V) → D.k)
    (x : D.X) (hx : x ∈ (D.divisor (∑ i, c i • D.basis i)).support) :
    ∃ (w : D.universalDivisorScheme) (q : Spec (.of D.k)),
      D.universalFamilyMap w = D.parameterPoint c q ∧
      D.parameterProjection (D.universalDivisor.subschemeι w) = x := by
  have : IsIso (D.baseChangeToX D.k) := D.isIso_baseChangeToX D.k Function.bijective_id
  obtain ⟨y,rfl⟩ := (D.baseChangeToX D.k).homeomorph.surjective x
  have hy : y ∈ (D.specializedDivisor D.k c).support := by
    rw [D.specializedDivisor_self_eq_comap, Scheme.IdealSheafData.support_comap]
    exact hx
  rw [D.specializedDivisor_eq_comap, Scheme.IdealSheafData.support_comap] at hy
  have hmem : D.fibreParameterMap D.k c y ∈ Set.range D.universalDivisor.subschemeι := by
    rw [D.universalDivisor.range_subschemeι]
    exact hy
  obtain ⟨w, hw⟩ := hmem
  refine ⟨w, D.baseChangeToSpec D.k y, ?_, ?_⟩
  · change D.parameterBaseMap (D.universalDivisor.subschemeι w) = _
    rw [hw]
    exact atPoint (D.fibreParameterMap_comp_parameterBaseMap D.k c) y
  · rw [hw]
    exact atPoint (D.fibreParameterMap_comp_parameterProjection D.k c) y

#print axioms member_incidence
end HartshorneC.OddSplit
