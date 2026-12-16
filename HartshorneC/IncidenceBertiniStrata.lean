module

public import HartshorneC.IncidenceBertiniNodeData

@[expose] public noncomputable section

namespace HartshorneC.Configuration

open scoped Matrix
open MvPolynomial LineFrame

variable {k K α : Type} [Field k] [Field K] [Algebra k K] [Infinite k] [Fintype α]
variable {p d : ℕ} {ι : ZMod p →+* k} [Fintype (ZMod p)]
variable (D : Configuration ι)

/-- The union ideal that defines the linear system of containing hypersurfaces. -/
abbrev containingIdeal : Ideal (Poly k) := D.nodeInterpolationData.unionIdeal

/-- A basis of a specified degree of the containing linear system. -/
abbrev containingBasis :=
  Module.Basis α k (idealDegree D.containingIdeal (d + 1))

/-- The extension of a marked line to the coefficient field of the hypersurface. -/
abbrev lineOver (a : LineLabel p) : LineFrame K :=
  (D.lineByLabel a).map (algebraMap k K)

omit [Infinite k] [Fintype (ZMod p)] in
private theorem lineSpan_adjoin_iff (a : LineLabel p) {γ : Type} (x : γ → K)
    (u : Fin 4 → IntermediateField.adjoin k (Set.range x)) :
    u ∈ ((D.lineByLabel a).map (algebraMap k (IntermediateField.adjoin k (Set.range x)))).frameSpan ↔
      (IntermediateField.val (IntermediateField.adjoin k (Set.range x)) ∘ u) ∈ (D.lineOver a).frameSpan := by
  obtain ⟨P⟩ := (D.lineByLabel a).nonempty_unitMinor_of_independent (D.lineByLabel_independent a)
  exact (P.frameSpan_baseChange_iff _ u).symm

/-- A normalized point off the arrangement imposes four independent jets on
the coefficient tuple and has at most three parameters. -/
theorem genericForm_not_singular_off_lines (B : D.containingBasis (d := d)) (c : α → K)
    (hc : AlgebraicIndependent k c) (hd : Fintype.card (LineLabel p) ≤ d)
    (v : Fin 4 → K) (j : Fin 4) (hj : v j = 1)
    (hOff : ∀ a, v ∉ (D.lineOver a).frameSpan) :
    ¬ vanishingGradient (genericForm B c) v := by
  classical
  let x : Fin 3 → K := fun r => v (j.succAbove r)
  let E := IntermediateField.adjoin k (Set.range x)
  let u : Fin 4 → E := fun i => ⟨v i, chart_coordinates_mem_adjoin_three hj i⟩
  have huj : u j = 1 := Subtype.ext hj
  have hOff' (a) : u ∉ ((D.lineByLabel a).map (algebraMap k E)).frameSpan :=
    fun h => hOff a ((D.lineSpan_adjoin_iff a x u).mp h)
  obtain ⟨W, hWdeg, hWval, hW⟩ := exists_covering_weight D.lineByLabel Finset.univ
    (fun a _ => D.lineByLabel_independent a) u (fun a _ => hOff' a)
    j (by rw [huj]; exact one_ne_zero) d (Finset.card_univ.trans_le hd)
  have hWI : W ∈ D.containingIdeal := Ideal.mem_iInf.mpr (fun a => hW a (Finset.mem_univ _))
  have hs := jetMatrix_surjective_of_linear_multiples B u j (by rw [huj]; exact one_ne_zero)
    hWI hWdeg hWval
  exact genericForm_not_vanishingGradient_of_jet_surjective B c hc x u _ hs (by decide)

/-- A normalized point on just one marked line imposes two independent
normal derivatives and has at most one parameter. -/
theorem genericForm_not_singular_on_single_line (B : D.containingBasis (d := d)) (c : α → K)
    (hc : AlgebraicIndependent k c) (hd : Fintype.card (LineLabel p) ≤ d)
    (v : Fin 4 → K) (j : Fin 4) (hj : v j = 1)
    (a : LineLabel p) (hOn : v ∈ (D.lineOver a).frameSpan)
    (hOff : ∀ b, b ≠ a → v ∉ (D.lineOver b).frameSpan) :
    ¬ vanishingGradient (genericForm B c) v := by
  classical
  obtain ⟨x, hx⟩ := (D.lineByLabel a).chart_coordinates_mem_adjoin_one hj hOn
  let E := IntermediateField.adjoin k (Set.range x)
  let u : Fin 4 → E := fun i => ⟨v i, hx i⟩
  have huj : u j = 1 := Subtype.ext hj
  have hOn' : u ∈ ((D.lineByLabel a).map (algebraMap k E)).frameSpan :=
    (D.lineSpan_adjoin_iff a x u).mpr hOn
  let s := (Finset.univ : Finset (LineLabel p)).erase a
  have hOff' (b : LineLabel p) (hb : b ∈ s) :
      u ∉ ((D.lineByLabel b).map (algebraMap k E)).frameSpan :=
    fun h => hOff b (Finset.mem_erase.mp hb).1 ((D.lineSpan_adjoin_iff b x u).mp h)
  obtain ⟨W, hWdeg, hWval, hW⟩ := exists_covering_weight D.lineByLabel s
    (fun b _ => D.lineByLabel_independent b) u hOff' j (by rw [huj]; exact one_ne_zero) d
    ((Finset.card_le_univ s).trans hd)
  obtain ⟨P⟩ := (D.lineByLabel a).nonempty_unitMinor_of_independent (D.lineByLabel_independent a)
  obtain ⟨ℓ, m, hℓi, hℓj, hmi, hmj, hℓm⟩ := P.exists_nonpivot_pair
  let g (i : Fin 2) : Poly k := P.equation (![ℓ, m] i)
  have hGdeg (i) : (g i).IsHomogeneous 1 := (P.equation (![ℓ, m] i)).property
  have hG (i) : aeval u (g i) = 0 := by
    have H := (P.equations_vanish_iff_frameSpan hℓi hℓj hmi hmj hℓm
      (algebraMap k E) u).mpr hOn'
    fin_cases i
    · exact H.1
    · exact H.2
  have hWG (i) : W * g i ∈ D.containingIdeal := by
    apply Ideal.mem_iInf.mpr
    intro b
    by_cases h : b = a
    · subst b
      exact (D.lineByLabel a).homogeneousIdeal.mul_mem_left W
        (P.lineGradedMap_equation (![ℓ, m] i))
    · have hb : b ∈ s := by simp [s, h]
      exact (D.lineByLabel b).homogeneousIdeal.mul_mem_right (g i) (hW b hb)
  have hD : IsUnit (Matrix.of fun r i : Fin 2 => aeval u (pderiv (![ℓ, m] r) (g i))) := by
    dsimp [g]
    rw [P.nonpivot_derivative_matrix hℓi hℓj hmi hmj hℓm u]
    exact isUnit_one
  have hs := jetMatrix_surjective_of_vanishing_linear_multiples B u ![ℓ, m]
    W g hWG hWdeg hGdeg hWval hG hD
  exact genericForm_not_vanishingGradient_of_jet_surjective B c hc x u _ hs (by decide)

/-- A normalized point on two marked branches is base rational and imposes
at least one independent normal derivative on the generic section. -/
theorem genericForm_not_singular_at_crossing (B : D.containingBasis (d := d)) (c : α → K)
    (hc : AlgebraicIndependent k c) (hd : Fintype.card (LineLabel p) ≤ d)
    (v : Fin 4 → K) (j : Fin 4) (hj : v j = 1)
    (a : Option (PrimePoint p)) (b : Bool ⊕ PrimeLine p)
    (hA : v ∈ (D.lineOver (.inl a)).frameSpan) (hB : v ∈ (D.lineOver (.inr b)).frameSpan)
    (hOff : ∀ l, l ≠ .inl a → l ≠ .inr b → v ∉ (D.lineOver l).frameSpan) :
    ¬ vanishingGradient (genericForm B c) v := by
  classical
  obtain ⟨w, hw⟩ := D.exists_base_normalized_node_vector a b hA hB j hj
  have hwj : w j = 1 := (algebraMap k K).injective (by
    simpa using (congrFun hw j).trans hj)
  have hwn : w ≠ 0 := by
    intro h
    rw [h] at hwj
    exact zero_ne_one hwj
  obtain ⟨P⟩ := (D.lineByLabel (.inl a)).nonempty_unitMinor_of_independent
    (D.lineByLabel_independent (.inl a))
  obtain ⟨Q⟩ := (D.lineByLabel (.inr b)).nonempty_unitMinor_of_independent
    (D.lineByLabel_independent (.inr b))
  have idMap (A : LineFrame k) : A.map (algebraMap k k) = A := by cases A; rfl
  have hWA : w ∈ (D.lineByLabel (.inl a)).frameSpan := by
    have h := (P.frameSpan_baseChange_iff (Algebra.ofId k K) w).mp (hw.symm ▸ hA)
    rwa [idMap] at h
  have hWB : w ∈ (D.lineByLabel (.inr b)).frameSpan := by
    have h := (Q.frameSpan_baseChange_iff (Algebra.ofId k K) w).mp (hw.symm ▸ hB)
    rwa [idMap] at h
  obtain ⟨ℓ, hℓ, hℓA, hℓB⟩ := exists_plane_covector (D.lineByLabel_independent (.inl a))
    hwn hWA hWB
  obtain ⟨r, hr⟩ : ∃ r : Fin 4, ℓ r ≠ 0 := by
    by_contra! h
    exact hℓ (funext h)
  let x : Empty → K := Empty.elim
  let E := IntermediateField.adjoin k (Set.range x)
  let u : Fin 4 → E := fun i => ⟨v i, by rw [← hw]; exact E.algebraMap_mem _⟩
  have huj : u j = 1 := Subtype.ext hj
  let s := ((Finset.univ : Finset (LineLabel p)).erase (.inl a)).erase (.inr b)
  have hOff' (l : LineLabel p) (hl : l ∈ s) :
      u ∉ ((D.lineByLabel l).map (algebraMap k E)).frameSpan :=
    fun h => hOff l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      (Finset.mem_erase.mp hl).1 ((D.lineSpan_adjoin_iff l x u).mp h)
  obtain ⟨W, hWdeg, hWval, hW⟩ := exists_covering_weight D.lineByLabel s
    (fun l _ => D.lineByLabel_independent l) u hOff' j (by rw [huj]; exact one_ne_zero) d
    ((Finset.card_le_univ s).trans hd)
  let g (_ : Fin 1) : Poly k := linearPolynomial ℓ
  have hGdeg (i) : (g i).IsHomogeneous 1 := linearPolynomial_homogeneous ℓ
  have hG (i) : aeval u (g i) = 0 := by
    have hzero : eval w (linearPolynomial ℓ) = 0 :=
      (D.lineByLabel (.inl a)).homogeneousIdeal_le_eval_ker hWA hℓA
    have hMap : algebraMap k E ∘ w = u := by
      funext i
      exact Subtype.ext (congrFun hw i)
    have hV := jetAt_baseChange (k := k) w (Algebra.ofId k E) none (linearPolynomial ℓ)
    simp only [jetAt_none] at hV
    change algebraMap k E (eval w (linearPolynomial ℓ)) =
      aeval (algebraMap k E ∘ w) (linearPolynomial ℓ) at hV
    rw [hzero, map_zero, hMap] at hV
    exact hV.symm
  have hWG (i) : W * g i ∈ D.containingIdeal := by
    apply Ideal.mem_iInf.mpr
    intro l
    by_cases hla : l = .inl a
    · subst l
      exact (D.lineByLabel (.inl a)).homogeneousIdeal.mul_mem_left W hℓA
    by_cases hlb : l = .inr b
    · subst l
      exact (D.lineByLabel (.inr b)).homogeneousIdeal.mul_mem_left W hℓB
    have hl : l ∈ s := by simp [s, hla, hlb]
    exact (D.lineByLabel l).homogeneousIdeal.mul_mem_right _ (hW l hl)
  let idx : Fin 1 → Fin 4 := fun _ => r
  have hD : IsUnit (Matrix.of fun i i' : Fin 1 => aeval u (pderiv (idx i) (g i'))) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_fin_one]
    simpa [idx, g, pderiv_linearPolynomial, isUnit_iff_ne_zero] using hr
  have hs := jetMatrix_surjective_of_vanishing_linear_multiples B u idx
    W g hWG hWdeg hGdeg hWval hG hD
  exact genericForm_not_vanishingGradient_of_jet_surjective B c hc x u _ hs (by decide)

end HartshorneC.Configuration
