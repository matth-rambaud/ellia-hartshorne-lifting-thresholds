module

public import HartshorneC.DivisorIntersection
public import HartshorneC.IncidenceAdapted

@[expose] public section

open IsDiscreteValuationRing
open scoped Matrix

namespace HartshorneC

/-- A primitive kernel vector over a faithful algebra forces the determinant
to vanish already over the base. -/
theorem det_eq_zero_of_kernel_over_injective
    {A B I : Type*} [CommRing A] [CommRing B] [Fintype I] [DecidableEq I]
    (φ : A →+* B) (hφ : Function.Injective φ) (M : Matrix I I A)
    (w : I → B) (hw : M.map φ *ᵥ w = 0) {j : I} (hj : IsUnit (w j)) :
    M.det = 0 := by
  have h : (M.map φ).det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hw hj.mem_nonZeroDivisors
  apply hφ
  rw [map_zero, φ.map_det]
  exact h

/-- When a cofactor survives reduction, an adjugate column can be rescaled
to lift any prescribed residue kernel vector. -/
theorem lift_kernel_vector_of_det_zero_of_cofactor
    {A K I : Type*} [CommRing A] [Field K] [Fintype I] [DecidableEq I]
    (red : A →+* K) (hs : Function.Surjective red) (M : Matrix I I A)
    (hdet : M.det = 0) (v : I → K) (hv : M.map red *ᵥ v = 0)
    (i j : I) (hminor : (M.map red).adjugate j i ≠ 0) :
    ∃ w : I → A, M *ᵥ w = 0 ∧ red ∘ w = v := by
  let c := Matrix.cramer M (Pi.single i 1)
  have hc : M *ᵥ c = 0 := by rw [Matrix.mulVec_cramer, hdet, zero_smul]
  have hcj : c j = M.adjugate j i := by
    simp [c, Matrix.cramer_eq_adjugate_mulVec]
  have hc₀ : red (c j) ≠ 0 := by
    rw [hcj]
    change (red.mapMatrix M.adjugate) j i ≠ 0
    rwa [red.map_adjugate]
  obtain ⟨a, ha⟩ := hs (v j / red (c j))
  let w := a • c
  have hw : M *ᵥ w = 0 := by rw [Matrix.mulVec_smul, hc, smul_zero]
  have hw₀ : M.map red *ᵥ (red ∘ w) = 0 := by
    funext k
    rw [← red.map_mulVec, hw]
    exact map_zero red
  have hwj : (red ∘ w) j = v j := by
    change red (a * c j) = v j
    rw [map_mul, ha, div_mul_cancel₀ _ hc₀]
  let N := (M.map red).updateRow i (Pi.single j 1)
  have hN : Function.Injective N.mulVec := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr (by
      rwa [← Matrix.adjugate_apply])))
  refine ⟨w, hw, hN ?_⟩
  change (M.map red).updateRow i (Pi.single j 1) *ᵥ (red ∘ w) =
    (M.map red).updateRow i (Pi.single j 1) *ᵥ v
  rw [Matrix.updateRow_mulVec, Matrix.updateRow_mulVec, hw₀, hv,
    single_one_dotProduct, single_one_dotProduct, hwj]

/-- A coefficient with nonzero residue in a truncated DVR is a unit. -/
theorem isUnit_trunc_of_residue_ne_zero
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    (π : R) (hπ : Irreducible π) (n : ℕ) (red : Trunc π n →+* K)
    (ht : red (truncMap π n π) = 0) (a : Trunc π n) (ha : red a ≠ 0) :
    IsUnit a := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective a
  change truncMap π n r = a at hr
  subst a
  have hr₀ : r ≠ 0 := by
    rintro rfl
    exact ha (by rw [map_zero, map_zero])
  obtain ⟨k, u, hu⟩ := eq_unit_mul_pow_irreducible hr₀ hπ
  cases k with
  | zero =>
      rw [hu, pow_zero, mul_one]
      exact u.isUnit.map (truncMap π n)
  | succ k =>
      exfalso
      apply ha
      rw [hu, map_mul, map_mul, map_pow, map_pow, ht, zero_pow (Nat.succ_ne_zero k), mul_zero]

namespace LineFrame

/-- The kernel records equality between the two homogeneous points. -/
def crossMatrix {A : Type*} [CommRing A] (L L' : LineFrame A) :
    Matrix (Fin 4) (Fin 4) A :=
  Matrix.of (fun i => ![L.first i, L.second i, -L'.first i, -L'.second i])

@[simp] theorem crossMatrix_map
    {A B : Type*} [CommRing A] [CommRing B]
    (L L' : LineFrame A) (φ : A →+* B) :
    (L.crossMatrix L').map φ = (L.map φ).crossMatrix (L'.map φ) := by
  ext i j
  fin_cases j <;> simp [crossMatrix, LineFrame.map]

theorem crossMatrix_mulVec_eq_zero_iff
    {A : Type*} [CommRing A] (L L' : LineFrame A) (s t u v : A) :
    L.crossMatrix L' *ᵥ ![s, t, u, v] = 0 ↔
      L.atCoords s t = L'.atCoords u v := by
  have h (i : Fin 4) : (L.crossMatrix L' *ᵥ ![s, t, u, v]) i =
      L.atCoords s t i - L'.atCoords u v i := by
    simp [Matrix.mulVec, dotProduct, crossMatrix, Fin.sum_univ_four, atCoords]
    ring
  constructor
  · intro hz
    funext i
    exact sub_eq_zero.mp ((h i).symm.trans (congrFun hz i))
  · intro hz
    funext i
    exact (h i).trans (sub_eq_zero.mpr (congrFun hz i))

/-- Once a primitive intersection is known over a faithful algebra, a
transverse reduced crossing lifts with its specified coordinates. -/
theorem crossing_lift_of_injective
    {A B K : Type*} [CommRing A] [CommRing B] [Field K]
    (L L' : LineFrame A) (φ : A →+* B) (hφ : Function.Injective φ)
    (red : A →+* K) (hs : Function.Surjective red)
    (hunit : ∀ a : A, red a ≠ 0 → IsUnit a)
    (w : Fin 4 → B) (hw : (L.crossMatrix L').map φ *ᵥ w = 0)
    (hwprim : ∃ k, IsUnit (w k))
    (s₀ t₀ u₀ v₀ : K) (hprim : s₀ ≠ 0 ∨ t₀ ≠ 0)
    (hred : (L.crossMatrix L').map red *ᵥ ![s₀, t₀, u₀, v₀] = 0)
    (hminor : ∃ i j, ((L.crossMatrix L').map red).adjugate j i ≠ 0) :
    ∃ s t u v : A, (IsUnit s ∨ IsUnit t) ∧ L.atCoords s t = L'.atCoords u v ∧
      red s = s₀ ∧ red t = t₀ ∧ red u = u₀ ∧ red v = v₀ := by
  obtain ⟨k, hk⟩ := hwprim
  obtain ⟨i, j, hij⟩ := hminor
  have hdet := det_eq_zero_of_kernel_over_injective φ hφ (L.crossMatrix L') w hw hk
  obtain ⟨z, hz, hz₀⟩ := lift_kernel_vector_of_det_zero_of_cofactor red hs
    (L.crossMatrix L') hdet ![s₀, t₀, u₀, v₀] hred i j hij
  have hzvec : ![z 0, z 1, z 2, z 3] = z := by
    funext j
    fin_cases j <;> rfl
  have hzs : red (z 0) = s₀ := congrFun hz₀ 0
  have hzt : red (z 1) = t₀ := congrFun hz₀ 1
  have hzu : red (z 2) = u₀ := congrFun hz₀ 2
  have hzv : red (z 3) = v₀ := congrFun hz₀ 3
  refine ⟨z 0, z 1, z 2, z 3, ?_, ?_, hzs, hzt, hzu, hzv⟩
  · exact hprim.imp (fun hs' => hunit _ (hzs.symm ▸ hs')) (fun ht' => hunit _ (hzt.symm ▸ ht'))
  · exact (crossMatrix_mulVec_eq_zero_iff L L' _ _ _ _).mp (hzvec.symm ▸ hz)

/-- A primitive intersection over the local algebra cut out by two
special-fibre regular equations gives a crossing over the truncated DVR
with the prescribed residue coordinates. -/
theorem crossing_lift_after_two_cuts
    {R B K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing B]
    [Field K] (π : R) (hπ : Irreducible π) (n : ℕ)
    [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B]
    (L L' : LineFrame (Trunc π n)) (a b : B)
    (ha : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, t ∣ a * x → t ∣ x)
    (hb : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, b * x ∈ Ideal.span ({a, t} : Set B) → x ∈ Ideal.span ({a, t} : Set B))
    (hne : let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
      let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
      ¬ qᵦ (qₐ (algebraMap (Trunc π n) B (truncMap π n π))) ∣ 1)
    (red : Trunc π n →+* K) (hs : Function.Surjective red)
    (ht : red (truncMap π n π) = 0)
    (s₀ t₀ u₀ v₀ : K) (hprim : s₀ ≠ 0 ∨ t₀ ≠ 0)
    (hred : (L.crossMatrix L').map red *ᵥ ![s₀, t₀, u₀, v₀] = 0)
    (hminor : ∃ i j, ((L.crossMatrix L').map red).adjugate j i ≠ 0) :
    let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
    let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
    let φ := (qᵦ.comp qₐ).comp (algebraMap (Trunc π n) B)
    ∀ w, (L.crossMatrix L').map φ *ᵥ w = 0 → (∃ k, IsUnit (w k)) →
      ∃ s t u v : Trunc π n, (IsUnit s ∨ IsUnit t) ∧ L.atCoords s t = L'.atCoords u v ∧
        red s = s₀ ∧ red t = t₀ ∧ red u = u₀ ∧ red v = v₀ := by
  dsimp only
  intro w hw hwprim
  exact crossing_lift_of_injective L L' _ (trunc_injective_after_two_cuts π hπ n a b ha hb hne)
    red hs (isUnit_trunc_of_residue_ne_zero π hπ n red ht) w hw hwprim
    s₀ t₀ u₀ v₀ hprim hred hminor

/-- A crossing can be transported from a faithful extension using any
reduced crossing whose transverse cofactor survives. -/
theorem crosses_of_mapped_crosses_of_cofactor
    {A B K : Type*} [CommRing A] [CommRing B] [Field K]
    (L L' : LineFrame A) (φ : A →+* B) (hφ : Function.Injective φ)
    (red : A →+* K) (hs : Function.Surjective red)
    (hunit : ∀ a : A, red a ≠ 0 → IsUnit a)
    (hB : (L.map φ).crosses (L'.map φ))
    (hK : (L.map red).crosses (L'.map red))
    (hminor : ∃ i j, ((L.map red).crossMatrix (L'.map red)).adjugate j i ≠ 0) :
    L.crosses L' := by
  obtain ⟨sB, tB, uB, vB, hBprim, hB⟩ := hB
  obtain ⟨s₀, t₀, u₀, v₀, hKprim, hK⟩ := hK
  have hBker : (L.crossMatrix L').map φ *ᵥ ![sB, tB, uB, vB] = 0 := by
    rw [crossMatrix_map]
    exact (crossMatrix_mulVec_eq_zero_iff _ _ _ _ _ _).mpr hB
  have hBunit : ∃ k, IsUnit (![sB, tB, uB, vB] k) :=
    hBprim.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  have hKker : (L.crossMatrix L').map red *ᵥ ![s₀, t₀, u₀, v₀] = 0 := by
    rw [crossMatrix_map]
    exact (crossMatrix_mulVec_eq_zero_iff _ _ _ _ _ _).mpr hK
  obtain ⟨s, t, u, v, hprim, hcross, -⟩ := crossing_lift_of_injective L L' φ hφ
    red hs hunit _ hBker hBunit s₀ t₀ u₀ v₀ (hKprim.imp IsUnit.ne_zero IsUnit.ne_zero)
    hKker (by simpa only [crossMatrix_map] using hminor)
  exact ⟨s, t, u, v, hprim, hcross⟩

/-- Crossings descend along a bijective coefficient map. This applies when
the intersection algebra on the special fibre is a single rational point. -/
theorem crosses_of_mapped_crosses_of_bijective
    {A B : Type*} [CommRing A] [CommRing B]
    (L L' : LineFrame A) (φ : A →+* B) (hφ : Function.Bijective φ)
    (hB : (L.map φ).crosses (L'.map φ)) :
    L.crosses L' := by
  let e := RingEquiv.ofBijective φ hφ
  obtain ⟨s, t, u, v, hprim, hcross⟩ := hB
  refine ⟨e.symm s, e.symm t, e.symm u, e.symm v,
    hprim.imp (fun hs => hs.map e.symm.toMonoidHom) (fun ht => ht.map e.symm.toMonoidHom), ?_⟩
  funext i
  apply e.injective
  have he (x : B) : φ (e.symm x) = x := e.apply_symm_apply x
  change φ (L.atCoords (e.symm s) (e.symm t) i) =
    φ (L'.atCoords (e.symm u) (e.symm v) i)
  simpa [atCoords, LineFrame.map, he] using congrFun hcross i

/-- A primitive crossing over the intersection algebra descends to the
truncated DVR when the special-fibre intersection is one rational point. -/
theorem crosses_after_two_cuts_of_rational_fibre
    {R B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing B]
    (π : R) (hπ : Irreducible π) (n : ℕ)
    [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B]
    (L L' : LineFrame (Trunc π n)) (a b : B)
    (ha : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, t ∣ a * x → t ∣ x)
    (hb : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, b * x ∈ Ideal.span ({a, t} : Set B) → x ∈ Ideal.span ({a, t} : Set B))
    (hne : let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
      let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
      ¬ qᵦ (qₐ (algebraMap (Trunc π n) B (truncMap π n π))) ∣ 1)
    (hs : let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
      let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
      let φ := (qᵦ.comp qₐ).comp (algebraMap (Trunc π n) B)
      Function.Surjective
        ((Ideal.Quotient.mk (Ideal.span {φ (truncMap π n π)})).comp φ))
    (hB : let qₐ := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
      let qᵦ := Ideal.Quotient.mk (Ideal.span {qₐ b})
      let φ := (qᵦ.comp qₐ).comp (algebraMap (Trunc π n) B)
      (L.map φ).crosses (L'.map φ)) :
    L.crosses L' :=
  crosses_of_mapped_crosses_of_bijective L L' _
    (trunc_bijective_after_two_cuts π hπ n a b ha hb hne hs) hB

end LineFrame

end HartshorneC
