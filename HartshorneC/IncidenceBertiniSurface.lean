module

public import HartshorneC.IncidenceBertiniStrata
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public noncomputable section

namespace HartshorneC

open scoped Matrix
open MvPolynomial LineFrame

variable {k K α : Type} [Field k] [Field K] [Algebra k K] [Fintype α]

theorem genericForm_homogeneous {I : Ideal (Poly k)} {d : ℕ}
    (B : Module.Basis α k (idealDegree I d)) (c : α → K) :
    (genericForm B c).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ (fun i _ =>
    (((B i).property.1 : (B i : Poly k).IsHomogeneous d).map (algebraMap k K)).C_mul (c i))

theorem vanishingGradient_smul {F : Poly K} {d : ℕ} (hF : F.IsHomogeneous d)
    {v : Fin 4 → K} (h : vanishingGradient F v) (a : K) :
    vanishingGradient F (a • v) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [hF.eval_smul, h.1, mul_zero]
  · rw [hF.pderiv.eval_smul, h.2, mul_zero]

omit [Algebra k K] in
theorem LineFrame.lineGradedMap_map (A : LineFrame k) (f : k →+* K) (q : Poly k) :
    (A.map f).lineGradedMap (MvPolynomial.map f q) =
      MvPolynomial.map f (A.lineGradedMap q) := by
  have h : (A.map f).lineGradedMap.toRingHom.comp (MvPolynomial.map f) =
      (MvPolynomial.map f).comp A.lineGradedMap.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C]
      change (A.map f).lineGradedMap (C (f a)) = MvPolynomial.map f (A.lineGradedMap (C a))
      rw [lineGradedMap_C, lineGradedMap_C, MvPolynomial.map_C]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X]
      change (A.map f).lineGradedMap (X i) = MvPolynomial.map f (A.lineGradedMap (X i))
      rw [lineGradedMap_X, lineGradedMap_X]
      simp [LineFrame.coordImage]
  exact DFunLike.congr_fun h q

namespace Configuration

variable {p d : ℕ} {ι : ZMod p →+* k} [Infinite k] [Fintype (ZMod p)]
variable (D : Configuration ι)

omit [Infinite k] [Fintype (ZMod p)] in
/-- The generic section vanishes along every marked line. -/
theorem genericForm_mem_line_ideal (B : D.containingBasis (d := d)) (c : α → K)
    (a : LineLabel p) : genericForm B c ∈ (D.lineOver a).homogeneousIdeal := by
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_left
  change (D.lineOver a).lineGradedMap (MvPolynomial.map (algebraMap k K) (B i : Poly k)) = 0
  rw [LineFrame.lineGradedMap_map]
  have hi : (B i : Poly k) ∈ (D.lineByLabel a).homogeneousIdeal :=
    Ideal.mem_iInf.mp (B i).property.2 a
  change (D.lineByLabel a).lineGradedMap (B i : Poly k) = 0 at hi
  rw [hi, map_zero]

private theorem genericForm_not_singular_normalized (B : D.containingBasis (d := d))
    (c : α → K) (hc : AlgebraicIndependent k c) (hd : Fintype.card (LineLabel p) ≤ d)
    (v : Fin 4 → K) (j : Fin 4) (hj : v j = 1) :
    ¬ vanishingGradient (genericForm B c) v := by
  classical
  let On (l : LineLabel p) := v ∈ (D.lineOver l).frameSpan
  have hv : v ≠ 0 := by
    intro h
    rw [h] at hj
    exact zero_ne_one hj
  by_cases hn : ∃ a, On a
  · obtain ⟨a, ha⟩ := hn
    by_cases hm : ∃ b, b ≠ a ∧ On b
    · obtain ⟨b, hba, hb⟩ := hm
      have opposite : ∃ i j, On (.inl i) ∧ On (.inr j) := by
        rcases a with a | a <;> rcases b with b | b
        · exact (skew_no_common_vector
            (LineFrame.skew_map_coefficients
              (D.left_skew (fun h => hba (congrArg Sum.inl h))) (algebraMap k K)) hv hb ha).elim
        · exact ⟨a, b, ha, hb⟩
        · exact ⟨b, a, hb, ha⟩
        · exact (skew_no_common_vector
            (LineFrame.skew_map_coefficients
              (D.right_skew (fun h => hba (congrArg Sum.inr h))) (algebraMap k K)) hv hb ha).elim
      obtain ⟨i, r, hi, hr⟩ := opposite
      have hOff (l : LineLabel p) (hL : l ≠ .inl i) (hR : l ≠ .inr r) : ¬ On l := by
        intro hl
        rcases l with i' | r'
        · exact skew_no_common_vector
            (LineFrame.skew_map_coefficients
              (D.left_skew (fun h => hL (congrArg Sum.inl h))) (algebraMap k K)) hv hl hi
        · exact skew_no_common_vector
            (LineFrame.skew_map_coefficients
              (D.right_skew (fun h => hR (congrArg Sum.inr h))) (algebraMap k K)) hv hl hr
      exact D.genericForm_not_singular_at_crossing B c hc hd v j hj i r hi hr hOff
    · exact D.genericForm_not_singular_on_single_line B c hc hd v j hj a ha
        (fun b hba hb => hm ⟨b, hba, hb⟩)
  · exact D.genericForm_not_singular_off_lines B c hc hd v j hj
      (fun a ha => hn ⟨a, ha⟩)

/-- The generic section has no projective point where its value and all
ambient first derivatives vanish. The proof works in any extension field
in which the coefficient tuple remains algebraically independent. -/
theorem genericForm_not_singular (B : D.containingBasis (d := d))
    (c : α → K) (hc : AlgebraicIndependent k c) (hd : Fintype.card (LineLabel p) ≤ d)
    (v : Fin 4 → K) (hv : v ≠ 0) : ¬ vanishingGradient (genericForm B c) v := by
  intro h
  have hex : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hex
  let w := (v j)⁻¹ • v
  have hw : w j = 1 := inv_mul_cancel₀ hj
  exact D.genericForm_not_singular_normalized B c hc hd w j hw
    (vanishingGradient_smul (genericForm_homogeneous B c) h _)

end Configuration

theorem genericForm_map_coefficients {M : Type} [Field M] [Algebra k M]
    {I : Ideal (Poly k)} {d : ℕ} (B : Module.Basis α k (idealDegree I d))
    (c : α → K) (f : K →ₐ[k] M) :
    MvPolynomial.map f.toRingHom (genericForm B c) = genericForm B (f ∘ c) := by
  simp [genericForm, MvPolynomial.map_map]

/-- An algebraically closed field with an independent tuple indexed by `α`. -/
abbrev GenericCoefficientField (k α : Type) [Field k] :=
  AlgebraicClosure (FractionRing (MvPolynomial α k))

def genericCoefficients (k α : Type) [Field k] : α → GenericCoefficientField k α :=
  fun i => algebraMap (MvPolynomial α k) (GenericCoefficientField k α) (X i)

theorem genericCoefficients_independent (k α : Type) [Field k] :
    AlgebraicIndependent k (genericCoefficients k α) := by
  let P := MvPolynomial α k
  let L := FractionRing P
  let K := GenericCoefficientField k α
  let f : P →ₐ[k] L := IsScalarTower.toAlgHom k P L
  let g : L →ₐ[k] K := IsScalarTower.toAlgHom k L K
  have hf : Function.Injective f := IsFractionRing.injective P L
  have h := ((g.comp f).algebraicIndependent_iff (g.injective.comp hf)).mpr
    (MvPolynomial.algebraicIndependent_X α k)
  have heq : (⇑(g.comp f) ∘ X) = genericCoefficients k α := by
    funext j
    exact (IsScalarTower.algebraMap_apply P L K (X j)).symm
  rwa [heq] at h

namespace Configuration

variable {p : ℕ} {ι : ZMod p →+* k} [Infinite k] [Fintype (ZMod p)]

/-- Over the algebraic closure of a rational function field, the marked
configuration lies on a degree-`d + 1` hypersurface with no homogeneous
Jacobian singularity, provided `d` is at least the number of lines. -/
theorem exists_gradient_nonsingular_containing_form (D : Configuration ι) (d : ℕ)
    (hd : Fintype.card (LineLabel p) ≤ d) :
    ∃ m : ℕ, ∃ F : Poly (GenericCoefficientField k (Fin m)),
      F ≠ 0 ∧ F.IsHomogeneous (d + 1) ∧
      (∀ a, F ∈ (D.lineOver (K := GenericCoefficientField k (Fin m)) a).homogeneousIdeal) ∧
      ∀ (T : Type) [Field T] (f : GenericCoefficientField k (Fin m) →+* T)
        (v : Fin 4 → T), v ≠ 0 → ¬ vanishingGradient (MvPolynomial.map f F) v := by
  let V := idealDegree D.containingIdeal (d + 1)
  let m := Module.finrank k V
  let B := Module.finBasis k V
  let c := genericCoefficients k (Fin m)
  let F := genericForm B c
  have h (v : Fin 4 → GenericCoefficientField k (Fin m)) (hv : v ≠ 0) :
      ¬ vanishingGradient F v :=
    D.genericForm_not_singular B c (genericCoefficients_independent k (Fin m)) hd v hv
  refine ⟨m, F, ?_, genericForm_homogeneous B c, D.genericForm_mem_line_ideal B c, ?_⟩
  · intro hz
    let e : Fin 4 → GenericCoefficientField k (Fin m) := ![1, 0, 0, 0]
    have hNonzero : e ≠ 0 := by
      intro he
      have H := congrFun he 0
      simp [e] at H
    apply h e hNonzero
    simp [hz, vanishingGradient]
  · intro T _ f v hv
    let : Algebra k T := (f.comp (algebraMap k (GenericCoefficientField k (Fin m)))).toAlgebra
    let f' : GenericCoefficientField k (Fin m) →ₐ[k] T :=
      { toRingHom := f, commutes' := fun _ => rfl }
    change ¬ vanishingGradient (MvPolynomial.map f'.toRingHom (genericForm B c)) v
    rw [genericForm_map_coefficients]
    exact D.genericForm_not_singular B (f' ∘ c)
      ((f'.algebraicIndependent_iff f'.injective).mpr (genericCoefficients_independent k (Fin m)))
      hd v hv

end Configuration
end HartshorneC
