module

public import HartshorneC.IncidenceAdapted
import Mathlib.Tactic.FinCases

@[expose] public section

namespace HartshorneC.LineFrame

open scoped Matrix

variable {R K : Type*} [CommRing R] [Field K]
variable (red : R →+* K) [IsLocalHom red]

private theorem smul_coords (A : LineFrame R) (a s t : R) :
    a • A.atCoords s t = A.atCoords (a * s) (a * t) := by
  simp [atCoords, smul_add, smul_smul]

private theorem first_rebase (A : LineFrame R) (Q : Matrix (Fin 2) (Fin 2) R) :
    (A.rebase Q).first = A.atCoords (Q 0 0) (Q 1 0) := by
  funext i
  simp [rebase, ofMatrix, Matrix.col, Matrix.mul_apply, Fin.sum_univ_two, atCoords]

private theorem second_rebase (A : LineFrame R) (Q : Matrix (Fin 2) (Fin 2) R) :
    (A.rebase Q).second = A.atCoords (Q 0 1) (Q 1 1) := by
  funext i
  simp [rebase, ofMatrix, Matrix.col, Matrix.mul_apply, Fin.sum_univ_two, atCoords]

omit [IsLocalHom red] in
/-- Normalize the coordinates of a crossing with a line whose reduction vanishes
in one row, when that row is the second coordinate of the first frame. -/
private theorem first_endpoint {A U : LineFrame R} (j : Fin 4)
    (hA : (A.map red).matrix j = ![0, 1]) (hU : (U.map red).matrix j = 0)
    (crossing : A.crosses U) :
    ∃ v s t : R, red v = 0 ∧ A.atCoords 1 v = U.atCoords s t := by
  obtain ⟨a, b, s, t, hab, h⟩ := crossing
  have hA₀ : red (A.first j) = 0 := congrFun hA 0
  have hA₁ : red (A.second j) = 1 := congrFun hA 1
  have hU₀ : red (U.first j) = 0 := congrFun hU 0
  have hU₁ : red (U.second j) = 0 := congrFun hU 1
  have hb : red b = 0 := by
    simpa [atCoords, hA₀, hA₁, hU₀, hU₁] using congrArg red (congrFun h j)
  have ha : IsUnit a := hab.resolve_right fun hu => (hu.map red).ne_zero hb
  let inv : R := ↑ha.unit⁻¹
  have cancel : inv * a = 1 := ha.unit.inv_val
  refine ⟨inv * b, inv * s, inv * t, by simp [hb], ?_⟩
  have eq := congrArg (fun z : Fin 4 → R => inv • z) h
  simpa only [smul_coords, cancel] using eq

omit [IsLocalHom red] in
private theorem second_endpoint {A V : LineFrame R} (j : Fin 4)
    (hA : (A.map red).matrix j = ![1, 0]) (hV : (V.map red).matrix j = 0)
    (crossing : A.crosses V) :
    ∃ u s t : R, red u = 0 ∧ A.atCoords u 1 = V.atCoords s t := by
  obtain ⟨a, b, s, t, hab, h⟩ := crossing
  have hA₀ : red (A.first j) = 1 := congrFun hA 0
  have hA₁ : red (A.second j) = 0 := congrFun hA 1
  have hV₀ : red (V.first j) = 0 := congrFun hV 0
  have hV₁ : red (V.second j) = 0 := congrFun hV 1
  have ha : red a = 0 := by
    simpa [atCoords, hA₀, hA₁, hV₀, hV₁] using congrArg red (congrFun h j)
  have hb : IsUnit b := hab.resolve_left fun hu => (hu.map red).ne_zero ha
  let inv : R := ↑hb.unit⁻¹
  have cancel : inv * b = 1 := hb.unit.inv_val
  refine ⟨inv * a, inv * s, inv * t, by simp [ha], ?_⟩
  have eq := congrArg (fun z : Fin 4 → R => inv • z) h
  simpa only [smul_coords, cancel] using eq

/-- Replace a line frame by its two lifted endpoint vectors. Their reductions
remain the original two columns. -/
private theorem rebase_to_crossings {A U V : LineFrame R} (i j : Fin 4)
    (hi : (A.map red).matrix i = ![1, 0]) (hj : (A.map red).matrix j = ![0, 1])
    (hU : (U.map red).matrix j = 0) (hV : (V.map red).matrix i = 0)
    (hAU : A.crosses U) (hAV : A.crosses V) :
    ∃ B, A.HasRebase B ∧ B.map red = A.map red ∧
      (∃ s t, B.first = U.atCoords s t) ∧ (∃ s t, B.second = V.atCoords s t) := by
  obtain ⟨v, s, t, hv, hfirst⟩ := first_endpoint red j hj hU hAU
  obtain ⟨u, s', t', hu, hsecond⟩ := second_endpoint red i hi hV hAV
  let Q : Matrix (Fin 2) (Fin 2) R := !![1, u; v, 1]
  have hQ : Q.map red = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Q, hu, hv]
  refine ⟨A.rebase Q, ⟨Q, isUnit_matrix_of_map_eq_one red Q hQ, rfl⟩, ?_, ?_, ?_⟩
  · simp [hQ]
  · exact ⟨s, t, by simpa [first_rebase, Q] using hfirst⟩
  · exact ⟨s', t', by simpa [second_rebase, Q] using hsecond⟩

private theorem replace_first {A : LineFrame R} {z : Fin 4 → R}
    {s t : R} (hs : red s = 1) (ht : red t = 0) (h : z = A.atCoords s t) :
    A.HasRebase ⟨z, A.second⟩ := by
  let Q : Matrix (Fin 2) (Fin 2) R := !![s, 0; t, 1]
  have hQ : Q.map red = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Q, hs, ht]
  refine ⟨Q, isUnit_matrix_of_map_eq_one red Q hQ, ?_⟩
  apply (Function.LeftInverse.injective ofMatrix_matrix)
  ext i j
  fin_cases j
  · simp [first_rebase, Q, h]
  · simp [second_rebase, Q, atCoords]

private theorem replace_axisU_first {U : LineFrame R} {z : Fin 4 → R}
    (hU : U.map red = axisU) (hz : red ∘ z = (axisU (R := K)).first)
    {s t : R} (h : z = U.atCoords s t) :
    U.HasRebase ⟨z, U.second⟩ := by
  have hu₀ : red (U.first 0) = 1 := congrArg (fun L : LineFrame K => L.first 0) hU
  have hu₁ : red (U.first 1) = 0 := congrArg (fun L : LineFrame K => L.first 1) hU
  have hv₀ : red (U.second 0) = 0 := congrArg (fun L : LineFrame K => L.second 0) hU
  have hv₁ : red (U.second 1) = 1 := congrArg (fun L : LineFrame K => L.second 1) hU
  have hs : red s = 1 := by
    simpa [h, atCoords, hu₀, hv₀, axisU] using congrFun hz 0
  have ht : red t = 0 := by
    simpa [h, atCoords, hu₁, hv₁, axisU] using congrFun hz 1
  exact replace_first red hs ht h

private theorem replace_axisV_first {V : LineFrame R} {z : Fin 4 → R}
    (hV : V.map red = axisV) (hz : red ∘ z = (axisV (R := K)).first)
    {s t : R} (h : z = V.atCoords s t) :
    V.HasRebase ⟨z, V.second⟩ := by
  have hu₂ : red (V.first 2) = 1 := congrArg (fun L : LineFrame K => L.first 2) hV
  have hu₃ : red (V.first 3) = 0 := congrArg (fun L : LineFrame K => L.first 3) hV
  have hv₂ : red (V.second 2) = 0 := congrArg (fun L : LineFrame K => L.second 2) hV
  have hv₃ : red (V.second 3) = 1 := congrArg (fun L : LineFrame K => L.second 3) hV
  have hs : red s = 1 := by
    simpa [h, atCoords, hu₂, hv₂, axisV] using congrFun hz 2
  have ht : red t = 0 := by
    simpa [h, atCoords, hu₃, hv₃, axisV] using congrFun hz 3
  exact replace_first red hs ht h

/-- A common coordinate change, trivial on reduction, adapting the two axes
and the distinguished join. -/
structure Adapted (red : R →+* K) (U V S : LineFrame R) where
  transformMatrix : Matrix (Fin 4) (Fin 4) R
  transform_unit : IsUnit transformMatrix
  transform_reduction : transformMatrix.map red = 1
  U_rebase : (U.transform transformMatrix).HasRebase axisU
  V_rebase : (V.transform transformMatrix).HasRebase axisV
  star_rebase : (S.transform transformMatrix).HasRebase star

/-- Place both lifted axes and the distinguished join in their original positions. -/
theorem exists_adapted {U V S : LineFrame R}
    (hU : U.map red = axisU) (hV : V.map red = axisV) (hS : S.map red = star)
    (hSU : S.crosses U) (hSV : S.crosses V) : Nonempty (Adapted red U V S) := by
  have h0 : (S.map red).matrix 0 = ![1, 0] := by
    rw [hS]; funext j; fin_cases j <;> simp [star]
  have h2 : (S.map red).matrix 2 = ![0, 1] := by
    rw [hS]; funext j; fin_cases j <;> simp [star]
  have hU2 : (U.map red).matrix 2 = 0 := by
    rw [hU]; funext j; fin_cases j <;> simp [axisU]
  have hV0 : (V.map red).matrix 0 = 0 := by
    rw [hV]; funext j; fin_cases j <;> simp [axisV]
  obtain ⟨S', hSS', hS'red, ⟨s, t, hSU'⟩, ⟨s', t', hSV'⟩⟩ :=
    rebase_to_crossings red 0 2 h0 h2 hU2 hV0 hSU hSV
  have hS'red := hS'red.trans hS
  have hFirst : red ∘ S'.first = (axisU (R := K)).first := congrArg LineFrame.first hS'red
  have hSecond : red ∘ S'.second = (axisV (R := K)).first := congrArg LineFrame.second hS'red
  let U' : LineFrame R := ⟨S'.first, U.second⟩
  let V' : LineFrame R := ⟨S'.second, V.second⟩
  have hUU' : U.HasRebase U' := replace_axisU_first red hU hFirst hSU'
  have hVV' : V.HasRebase V' := replace_axisV_first red hV hSecond hSV'
  let F : Matrix (Fin 4) (Fin 4) R :=
    (Matrix.of ![S'.first, U.second, S'.second, V.second]).transpose
  have hF : F.map red = 1 := by
    ext i j
    fin_cases j
    · change red (S'.first i) = _
      rw [← map_first_apply, hS'red]
      fin_cases i <;> simp [star]
    · change red (U.second i) = _
      rw [← map_second_apply, hU]
      fin_cases i <;> simp [axisU]
    · change red (S'.second i) = _
      rw [← map_second_apply, hS'red]
      fin_cases i <;> simp [star]
    · change red (V.second i) = _
      rw [← map_second_apply, hV]
      fin_cases i <;> simp [axisV]
  have hunit := isUnit_matrix_of_map_eq_one red F hF
  have hInvUnit : IsUnit F⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hunit
  have hInv := Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det F).mp hunit)
  have reduce {A B : LineFrame R} (h : A.matrix = F * B.matrix) : A.transform F⁻¹ = B := by
    rw [transform, h, ← Matrix.mul_assoc, hInv]
    simp
  have hUU : U'.transform F⁻¹ = axisU := by
    apply reduce
    ext i j
    fin_cases j <;> simp [U', F, Matrix.mul_apply, Fin.sum_univ_four, axisU]
  have hVV : V'.transform F⁻¹ = axisV := by
    apply reduce
    ext i j
    fin_cases j <;> simp [V', F, Matrix.mul_apply, Fin.sum_univ_four, axisV]
  have hSS : S'.transform F⁻¹ = star := by
    apply reduce
    ext i j
    fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_four, star]
  exact ⟨⟨F⁻¹, hInvUnit, matrix_inverse_map_eq_one red F hunit hF,
    hUU ▸ hUU'.transform _, hVV ▸ hVV'.transform _, hSS ▸ hSS'.transform _⟩⟩

/-- Rebase a join into its two affine endpoints after adapting the two axes. -/
theorem normalize_join {A : LineFrame R} {x₀ y₀ : K}
    (hA : A.map red = join x₀ y₀) (hAU : A.crosses axisU) (hAV : A.crosses axisV) :
    ∃ x y : R, red x = x₀ ∧ red y = y₀ ∧ A.HasRebase (join x y) := by
  have h1 : (A.map red).matrix 1 = ![1, 0] := by
    rw [hA]; funext j; fin_cases j <;> simp [join]
  have h3 : (A.map red).matrix 3 = ![0, 1] := by
    rw [hA]; funext j; fin_cases j <;> simp [join]
  have hU3 : ((axisU (R := R)).map red).matrix 3 = 0 := by
    rw [map_axisU]; funext j; fin_cases j <;> simp [axisU]
  have hV1 : ((axisV (R := R)).map red).matrix 1 = 0 := by
    rw [map_axisV]; funext j; fin_cases j <;> simp [axisV]
  obtain ⟨B, hAB, hBred, ⟨s, t, hFirst⟩, ⟨u, v, hSecond⟩⟩ :=
    rebase_to_crossings red 1 3 h1 h3 hU3 hV1 hAU hAV
  have hB := hBred.trans hA
  have hs : red s = x₀ := by
    simpa [hFirst, atCoords, axisU, join] using congrArg (fun L : LineFrame K => L.first 0) hB
  have ht : red t = 1 := by
    simpa [hFirst, atCoords, axisU, join] using congrArg (fun L : LineFrame K => L.first 1) hB
  have hu : red u = y₀ := by
    simpa [hSecond, atCoords, axisV, join] using congrArg (fun L : LineFrame K => L.second 2) hB
  have hv : red v = 1 := by
    simpa [hSecond, atCoords, axisV, join] using congrArg (fun L : LineFrame K => L.second 3) hB
  have htUnit : IsUnit t := (isUnit_map_iff red t).mp (by rw [ht]; exact isUnit_one)
  have hvUnit : IsUnit v := (isUnit_map_iff red v).mp (by rw [hv]; exact isUnit_one)
  let tInv : R := ↑htUnit.unit⁻¹
  let vInv : R := ↑hvUnit.unit⁻¹
  have t_cancel : tInv * t = 1 := htUnit.unit.inv_val
  have v_cancel : vInv * v = 1 := hvUnit.unit.inv_val
  have hT : red tInv = 1 := by
    simpa [ht] using congrArg red t_cancel
  have hV : red vInv = 1 := by
    simpa [hv] using congrArg red v_cancel
  let x := tInv * s
  let y := vInv * u
  let Q : Matrix (Fin 2) (Fin 2) R := !![tInv, 0; 0, vInv]
  have hQ : Q.map red = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, hT, hV]
  have eqJoin : B.rebase Q = join x y := by
    apply (Function.LeftInverse.injective ofMatrix_matrix)
    ext i j
    fin_cases j
    · change (B.rebase Q).first i = (join x y).first i
      have hb : (B.rebase Q).first = tInv • B.first := by
        rw [first_rebase]
        change B.atCoords tInv 0 = _
        simp [atCoords]
      rw [hb, hFirst, smul_coords, t_cancel]
      fin_cases i <;> simp [atCoords, axisU, join, x]
    · change (B.rebase Q).second i = (join x y).second i
      have hb : (B.rebase Q).second = vInv • B.second := by
        rw [second_rebase]
        change B.atCoords 0 vInv = _
        simp [atCoords]
      rw [hb, hSecond, smul_coords, v_cancel]
      fin_cases i <;> simp [atCoords, axisV, join, y]
  exact ⟨x, y, by simp [x, hT, hs], by simp [y, hV, hu],
    hAB.trans ⟨Q, isUnit_matrix_of_map_eq_one red Q hQ, eqJoin⟩⟩

private def topMatrix (A : LineFrame R) : Matrix (Fin 2) (Fin 2) R :=
  !![A.first 0, A.second 0; A.first 1, A.second 1]

private theorem topMatrix_rebase (A : LineFrame R) (Q : Matrix (Fin 2) (Fin 2) R) :
    topMatrix (A.rebase Q) = topMatrix A * Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [topMatrix, first_rebase, second_rebase, atCoords, Matrix.mul_apply,
      Fin.sum_univ_two, mul_comm]

/-- Invert the first two coordinate rows of a lifted graph to obtain its
actual graph presentation. The four graph coefficients lift the originals. -/
theorem normalize_graph {A : LineFrame R} {c₀ d₀ f₀ g₀ : K}
    (hA : A.map red = graph c₀ d₀ f₀ g₀) :
    ∃ c d f g : R, red c = c₀ ∧ red d = d₀ ∧ red f = f₀ ∧ red g = g₀ ∧
      A.HasRebase (graph c d f g) := by
  let Q := topMatrix A
  have hQ : Q.map red = 1 := by
    have hmap : Q.map red = topMatrix (A.map red) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hmap, hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [topMatrix, graph]
  have hQunit := isUnit_matrix_of_map_eq_one red Q hQ
  have hInvUnit : IsUnit Q⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hQunit
  let B := A.rebase Q⁻¹
  have hBred : B.map red = graph c₀ d₀ f₀ g₀ := by
    simpa [B, matrix_inverse_map_eq_one red Q hQunit hQ] using hA
  have hTop : topMatrix B = 1 := by
    change topMatrix (A.rebase Q⁻¹) = 1
    rw [topMatrix_rebase, Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQunit)]
  have hc : red (B.first 2) = c₀ := congrArg (fun L : LineFrame K => L.first 2) hBred
  have hd : red (B.second 2) = d₀ := congrArg (fun L : LineFrame K => L.second 2) hBred
  have hf : red (B.first 3) = f₀ := congrArg (fun L : LineFrame K => L.first 3) hBred
  have hg : red (B.second 3) = g₀ := congrArg (fun L : LineFrame K => L.second 3) hBred
  refine ⟨B.first 2, B.second 2, B.first 3, B.second 3, hc, hd, hf, hg, Q⁻¹, hInvUnit, ?_⟩
  change B = graph (B.first 2) (B.second 2) (B.first 3) (B.second 3)
  apply (Function.LeftInverse.injective ofMatrix_matrix)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [graph]
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) hTop
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) hTop
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) hTop
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) hTop

end HartshorneC.LineFrame
