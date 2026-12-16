module

public import HartshorneC.IncidenceBertiniIntersection

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology

namespace HartshorneC

variable {k : Type} [Field k]

/-- Two crossing embedded lines form a pullback square with a rational
point over any common closed ambient subscheme. -/
theorem LineFrame.UnitMinor.exists_isPullback_at_rational_point {A B : LineFrame k}
    (P : A.UnitMinor) (Q : B.UnitMinor) (hA : A.independent)
    {w : Fin 4 → k} (hw : w ≠ 0) (hwA : w ∈ A.frameSpan) (hwB : w ∈ B.frameSpan)
    (hBA : ¬ B.frameSpan ≤ A.frameSpan)
    {X : Scheme} (i : X ⟶ polynomialP3 (.of k)) [Mono i]
    (a b : polynomialP1 (.of k) ⟶ X) (ha : a ≫ i = P.embedding) (hb : b ≫ i = Q.embedding) :
    ∃ (s t : Spec (.of k) ⟶ polynomialP1 (.of k)),
      IsPullback s t a b ∧ s ≫ a ≫ i ≫ projModelToSpec k 3 = 𝟙 _ := by
  let Y := pullback P.embedding Q.embedding
  let u := pullback.fst P.embedding Q.embedding
  let v := pullback.snd P.embedding Q.embedding
  let p : Y ⟶ Spec (.of k) := (u ≫ P.embedding) ≫ projModelToSpec k 3
  have : IsIso p := P.lineIntersection_isIso Q hA hw hwA hwB hBA
  let e : Spec (.of k) ≅ Y := (asIso p).symm
  let s := e.hom ≫ u
  let t := e.hom ≫ v
  have hs : s ≫ P.embedding = t ≫ Q.embedding := by
    simp only [s, t, Category.assoc, u, v, pullback.condition]
  have hP : IsPullback s t P.embedding Q.embedding :=
    IsPullback.of_iso_pullback ⟨hs⟩ e rfl rfl
  have hst : s ≫ a = t ≫ b := by
    apply (cancel_mono i).mp
    simpa only [Category.assoc, ha, hb] using hs
  refine ⟨s, t, IsPullback.of_isLimit (c := PullbackCone.mk s t hst) ?_, ?_⟩
  · let h (z : PullbackCone a b) : z.fst ≫ P.embedding = z.snd ≫ Q.embedding := by
      rw [← ha, ← hb, ← Category.assoc, ← Category.assoc, z.condition]
    refine PullbackCone.IsLimit.mk _ (fun z => hP.lift z.fst z.snd (h z)) ?_ ?_ ?_
    · intro z
      exact hP.lift_fst _ _ _
    · intro z
      exact hP.lift_snd _ _ _
    · intro z m hm hn
      apply hP.hom_ext
      · rw [hP.lift_fst]
        exact hm
      · rw [hP.lift_snd]
        exact hn
  · calc
      _ = e.hom ≫ p := by
        simp only [s, p, Category.assoc, reassoc_of% ha]
      _ = _ := (asIso p).inv_hom_id

namespace Configuration

open LineFrame

variable {p : ℕ} {ι : ZMod p →+* k} (D : Configuration ι)

theorem right_frameSpan_not_le_left (a : Option (PrimePoint p)) (b : Bool ⊕ PrimeLine p) :
    ¬ (D.rightLine b).frameSpan ≤ (D.leftLine a).frameSpan := by
  intro h
  have first := ((D.leftLine a).mem_frameSpan_iff _).mp (h (D.rightLine b).first_mem_frameSpan)
  have second := ((D.leftLine a).mem_frameSpan_iff _).mp (h (D.rightLine b).second_mem_frameSpan)
  obtain ⟨s, t, hs⟩ := first
  obtain ⟨u, v, hu⟩ := second
  rcases a with _ | a <;> rcases b with b | b
  · cases b
    · simpa [leftLine, rightLine, LineFrame.star, axisU, atCoords] using congrFun hu 1
    · simpa [leftLine, rightLine, LineFrame.star, axisV, atCoords] using congrFun hu 3
  · simpa [leftLine, rightLine, LineFrame.star, graph, atCoords] using congrFun hu 1
  · cases b
    · have h₁ : s = 0 := by simpa [leftLine, rightLine, LineFrame.join, axisU, atCoords] using congrFun hs 1
      simpa [leftLine, rightLine, LineFrame.join, axisU, atCoords, h₁] using congrFun hs 0
    · have h₃ : t = 0 := by simpa [leftLine, rightLine, LineFrame.join, axisV, atCoords] using congrFun hs 3
      simpa [leftLine, rightLine, LineFrame.join, axisV, atCoords, h₃] using congrFun hs 2
  · have h₁ : s = 0 := by simpa [leftLine, rightLine, LineFrame.join, graph, atCoords] using congrFun hs 1
    simpa [leftLine, rightLine, LineFrame.join, graph, atCoords, h₁] using congrFun hs 0

/-- At an edge label the two marked line embeddings into the surface form
an intersection square with a rational section of the structure map. -/
theorem exists_node_isPullback (n : NodeLabel ι)
    (P : (D.leftLine n.1.1).UnitMinor) (Q : (D.rightLine n.1.2).UnitMinor)
    {X : Scheme} (i : X ⟶ polynomialP3 (.of k)) [Mono i]
    (a b : polynomialP1 (.of k) ⟶ X) (ha : a ≫ i = P.embedding) (hb : b ≫ i = Q.embedding) :
    ∃ (s t : Spec (.of k) ⟶ polynomialP1 (.of k)),
      IsPullback s t a b ∧ s ≫ a ≫ i ≫ projModelToSpec k 3 = 𝟙 _ :=
  P.exists_isPullback_at_rational_point Q (D.lineByLabel_independent (.inl n.1.1))
    (D.nodeVector_ne_zero n) (D.nodeVector_mem_left n) (D.nodeVector_mem_right n)
    (D.right_frameSpan_not_le_left n.1.1 n.1.2) i a b ha hb

end Configuration
end HartshorneC
