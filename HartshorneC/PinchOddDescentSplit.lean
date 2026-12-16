module

public import HartshorneC.PinchOddDescentUnion
public import StacksFrontier.AlgebraicGeometry.Descent.EffectivityAlongCoproduct

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.OddSplit

/-- After an extension of the base has split into a coproduct, base change
of a morphism out of a scheme over the extension is computed summand by
summand. The two projections in the splitting may differ. -/
theorem isPullback_sigmaDesc_of_splitBase
    {I : Type} {S A B X : Scheme} {D : I → Scheme}
    (a : A ⟶ S) (b : B ⟶ S) (x : X ⟶ A)
    (l : ∀ t, D t ⟶ A) (r : ∀ t, D t ⟶ B)
    (h : IsPullback (Limits.Sigma.desc l) (Limits.Sigma.desc r) a b) :
    IsPullback (Limits.Sigma.desc (fun t => pullback.fst x (l t)))
      (Limits.Sigma.desc (fun t => pullback.snd x (l t) ≫ r t)) (x ≫ a) b := by
  have hp := isPullback_sigmaDesc_sigmaMap l (Over.mk x)
  have heq : Limits.Sigma.map (fun t => pullback.snd x (l t)) ≫ Limits.Sigma.desc r =
      Limits.Sigma.desc (fun t => pullback.snd x (l t) ≫ r t) := by
    apply Limits.Sigma.hom_ext
    intro t
    simp
  rw [← heq]
  exact hp.paste_vert h

/-- The projective ambient square of a split base change follows from its
square over the coefficient schemes and compatibility with the ambient maps. -/
theorem isPullback_ambient_of_splitBase
    {I : Type} {F K k : CommRingCat} (a : F ⟶ K) (b : F ⟶ k)
    {C : Scheme} (i : C ⟶ P3 K)
    (l : I → (Spec k ⟶ Spec K))
    (h : IsPullback (Limits.Sigma.desc l) (Limits.Sigma.desc (fun _ => 𝟙 (Spec k)))
      (Spec.map a) (Spec.map b))
    (j : ∀ t, pullback (i ≫ structureMap K) (l t) ⟶ P3 k)
    (hbase : ∀ t, j t ≫ structureMap k = pullback.snd (i ≫ structureMap K) (l t))
    (hambient : ∀ t, pullback.fst (i ≫ structureMap K) (l t) ≫ i ≫ ambientMap a =
      j t ≫ ambientMap b) :
    IsPullback (Limits.Sigma.desc (fun t => pullback.fst (i ≫ structureMap K) (l t)))
      (Limits.Sigma.desc j) (i ≫ ambientMap a) (ambientMap b) := by
  have hp := isPullback_sigmaDesc_of_splitBase (Spec.map a) (Spec.map b)
    (i ≫ structureMap K) l (fun _ => 𝟙 (Spec k)) h
  have hcomp : Limits.Sigma.desc j ≫ structureMap k =
      Limits.Sigma.desc (fun t => pullback.snd (i ≫ structureMap K) (l t)) := by
    apply Limits.Sigma.hom_ext
    intro t
    simp [hbase t]
  have hcomm : Limits.Sigma.desc (fun t => pullback.fst (i ≫ structureMap K) (l t)) ≫
      (i ≫ ambientMap a) = Limits.Sigma.desc j ≫ ambientMap b := by
    apply Limits.Sigma.hom_ext
    intro t
    simpa using hambient t
  refine IsPullback.of_bot ?_ hcomm (ambientMap_cartesian b)
  rw [hcomp, Category.assoc, ambientMap_structure, ← Category.assoc]
  simpa only [Category.comp_id] using hp

#print axioms isPullback_ambient_of_splitBase

end HartshorneC.OddSplit
