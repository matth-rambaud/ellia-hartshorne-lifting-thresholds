module

public import HartshorneC.IncidenceBertiniIntersectionPoint
public import HartshorneC.IncidenceBertiniIntersectionAlgebra

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k S : Type} [Field k] [CommRing S]

abbrev projectivePointRing (x : polynomialP3 (.of k)) :=
  Poly k ⧸ (show ProjectiveSpectrum (grading k) from x).asHomogeneousIdeal.toIdeal

/-- Every polynomial killed by line substitution belongs to the projective
prime at every point of the embedded line. -/
theorem LineFrame.UnitMinor.mem_projectivePrime_of_mem_range {A : LineFrame k}
    (P : A.UnitMinor) {x : polynomialP3 (.of k)} (hx : x ∈ Set.range P.embedding)
    {q : Poly k} (hq : A.lineGradedMap q = 0) :
    q ∈ (show ProjectiveSpectrum (grading k) from x).asHomogeneousIdeal := by
  obtain ⟨y, rfl⟩ := hx
  change A.lineGradedMap q ∈
    (show ProjectiveSpectrum (lineGrading k) from y).asHomogeneousIdeal
  rw [hq]
  exact Ideal.zero_mem (show ProjectiveSpectrum (lineGrading k) from y).asHomogeneousIdeal.toIdeal

/-- The projective coordinates in the homogeneous prime quotient of a
point on a line are given by its frame, also after further base change. -/
theorem LineFrame.UnitMinor.projectivePrime_map_atCoords {A : LineFrame k}
    (P : A.UnitMinor) {x : polynomialP3 (.of k)} (hx : x ∈ Set.range P.embedding)
    (ρ : projectivePointRing x →+* S) :
    let m : Poly k →+* S := ρ.comp (Ideal.Quotient.mk _)
    ∃ a b, (A.map (m.comp C)).atCoords a b = fun i => m (X i) := by
  dsimp only
  let m : Poly k →+* S := ρ.comp (Ideal.Quotient.mk _)
  have he : eval₂Hom (m.comp C) (fun i => m (X i)) = m := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  apply P.exists_atCoords_map_of_eval₂_equations
  intro i
  change eval₂Hom _ _ _ = _
  rw [he]
  change ρ (Ideal.Quotient.mk _ (P.equation i : Poly k)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr
    (P.mem_projectivePrime_of_mem_range hx (P.lineGradedMap_equation i)), map_zero]

theorem exists_projectivePointRing_coordinate_ne_zero (x : polynomialP3 (.of k)) :
    ∃ r : Fin 4, (Ideal.Quotient.mk _ (X r) : projectivePointRing x) ≠ 0 := by
  have hx : x ∈ ⨆ r : Fin 4, coordinateOpen k r := by
    rw [Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 3]
    trivial
  obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨r, fun h => (Proj.mem_basicOpen _ _ x).mp hr (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩

/-- Every scheme point shared by the two distinct lines lies in a fixed
standard chart containing the chosen common vector. -/
theorem LineFrame.UnitMinor.mem_coordinateOpen_of_common_point {A B : LineFrame k}
    (P : A.UnitMinor) (Q : B.UnitMinor) (hA : A.independent)
    {w : Fin 4 → k} {j : Fin 4} (hwj : w j ≠ 0)
    (hwA : w ∈ A.frameSpan) (hwB : w ∈ B.frameSpan) (hBA : ¬ B.frameSpan ≤ A.frameSpan)
    {x : polynomialP3 (.of k)} (hxA : x ∈ Set.range P.embedding) (hxB : x ∈ Set.range Q.embedding) :
    x ∈ coordinateOpen k j := by
  let f : k →+* projectivePointRing x := (Ideal.Quotient.mk _).comp C
  let v : Fin 4 → projectivePointRing x := fun i => Ideal.Quotient.mk _ (X i)
  obtain ⟨a, ha⟩ := LineFrame.common_frameSpan_map_eq_smul hA
    (fun h => hwj (by rw [h]; rfl)) hwA hwB hBA f
    (P.projectivePrime_map_atCoords hxA (RingHom.id _))
    (Q.projectivePrime_map_atCoords hxB (RingHom.id _))
  have ha0 : a ≠ 0 := by
    obtain ⟨r, hr⟩ := exists_projectivePointRing_coordinate_ne_zero x
    intro h0
    have h := congrFun ha r
    exact hr (by simpa [h0, v] using h)
  apply (Proj.mem_basicOpen _ _ x).mpr
  intro h
  have hj : v j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hj' : a * f (w j) = 0 := (congrFun ha j).symm.trans hj
  exact ha0 (((isUnit_iff_ne_zero.mpr hwj).map f).mul_left_eq_zero.mp hj')

/-- Skew frames have disjoint embedded projective lines, including all
scheme points. -/
theorem LineFrame.UnitMinor.disjoint_range_of_skew {A B : LineFrame k}
    (P : A.UnitMinor) (Q : B.UnitMinor) (h : A.skew B) :
    Disjoint (Set.range P.embedding) (Set.range Q.embedding) := by
  refine Set.disjoint_left.mpr fun x hxA hxB => ?_
  let R := projectivePointRing x
  let F := FractionRing R
  let q : Poly k →+* R := Ideal.Quotient.mk _
  let ρ : R →+* F := algebraMap R F
  let f : k →+* F := (ρ.comp q).comp C
  let v : Fin 4 → F := fun i => ρ (q (X i))
  obtain ⟨a, b, hab⟩ := P.projectivePrime_map_atCoords hxA ρ
  obtain ⟨c, d, hcd⟩ := Q.projectivePrime_map_atCoords hxB ρ
  have hskew := LineFrame.skew_map_coefficients h f
  obtain ⟨ha, hb, -, -⟩ := hskew a b c d (hab.trans hcd.symm)
  have hv : v = 0 := by simpa [ha, hb, LineFrame.atCoords] using hab.symm
  obtain ⟨r, hr⟩ := exists_projectivePointRing_coordinate_ne_zero x
  exact hr (IsFractionRing.injective R F ((congrFun hv r).trans ρ.map_zero.symm))

end HartshorneC
