module

public import StacksFrontier.AlgebraicGeometry.IdealSheafFromAffineFamily

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace HartshorneC

universe u

/-- Restriction of a regular function between two opens of a scheme. -/
abbrev chartRestrict {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    Γ(X, U) →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom

theorem chartRestrict_comp {X : Scheme.{u}} {U V W : X.Opens}
    (h : V ≤ U) (t : W ≤ V) (x : Γ(X, U)) :
    chartRestrict t (chartRestrict h x) = chartRestrict (t.trans h) x := by
  change ((X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE t).op).hom) x = _
  rw [← Functor.map_comp, ← op_comp]
  rfl

/-- Locally chosen functions whose restrictions differ by units on the
overlaps define a global quasi-coherent ideal. -/
theorem exists_idealSheaf_of_compatible_principal_charts
    {X : Scheme.{u}} {ι : Type*} (U : ι → X.affineOpens)
    (hU : ∀ x : X, ∃ i, x ∈ (U i).val) (a : ∀ i, Γ(X, (U i).val))
    (h : ∀ i j, ∃ c : Γ(X, (U i).val ⊓ (U j).val), IsUnit c ∧
      c * chartRestrict inf_le_left (a i) = chartRestrict inf_le_right (a j)) :
    ∃ I : X.IdealSheafData, ∀ i, I.ideal (U i) = Ideal.span {a i} := by
  classical
  let S (V : X.affineOpens) : Prop := ∃ i, V ≤ U i
  let J (V : X.affineOpens) : Ideal Γ(X, V) :=
    if hV : S V then Ideal.span {chartRestrict hV.choose_spec (a hV.choose)} else ⊤
  have hspan (i j : ι) (V : X.affineOpens) (hi : V ≤ U i) (hj : V ≤ U j) :
      Ideal.span {chartRestrict hi (a i)} = Ideal.span {chartRestrict hj (a j)} := by
    obtain ⟨c, hc, heq⟩ := h i j
    let r : Γ(X, (U i).val ⊓ (U j).val) →+* Γ(X, V) := chartRestrict (le_inf hi hj)
    have h' := congrArg r heq
    rw [map_mul] at h'
    change r c * chartRestrict (le_inf hi hj) (chartRestrict inf_le_left (a i)) =
      chartRestrict (le_inf hi hj) (chartRestrict inf_le_right (a j)) at h'
    rw [chartRestrict_comp, chartRestrict_comp] at h'
    rw [← h', Ideal.span_singleton_mul_left_unit (hc.map r)]
  have hJ (i : ι) (V : X.affineOpens) (hi : V ≤ U i) :
      J V = Ideal.span {chartRestrict hi (a i)} := by
    have hV : S V := ⟨i, hi⟩
    simp only [J, dite_eq_left hV]
    exact hspan _ i V hV.choose_spec hi
  have hcover (x : X) : ∃ V : X.affineOpens, S V ∧ x ∈ (V : X.Opens) := by
    obtain ⟨i, hi⟩ := hU x
    exact ⟨U i, ⟨i, le_rfl⟩, hi⟩
  have hbasic (V : X.affineOpens) (f : Γ(X, V)) (hV : S V) : S (X.affineBasicOpen f) := by
    obtain ⟨i, hi⟩ := hV
    exact ⟨i, (X.affineBasicOpen_le f).trans hi⟩
  have hcompat (V W : X.affineOpens) (hWV : W ≤ V) (hV : S V) (_ : S W) :
      (J V).map (X.presheaf.map (homOfLE hWV).op).hom = J W := by
    obtain ⟨i, hi⟩ := hV
    change (J V).map (chartRestrict hWV) = J W
    rw [hJ i V hi, hJ i W (hWV.trans hi), Ideal.map_span, Set.image_singleton,
      chartRestrict_comp]
  let I := Scheme.IdealSheafData.ofAffineFamily S J hcover hbasic hcompat
  refine ⟨I, fun i => ?_⟩
  have hi : I.ideal (U i) = J (U i) :=
    Scheme.IdealSheafData.ideal_ofAffineFamily S J hcover hbasic hcompat ⟨i, le_rfl⟩
  rw [hi, hJ i (U i) le_rfl]
  simp [chartRestrict]

#print axioms exists_idealSheaf_of_compatible_principal_charts

end HartshorneC
