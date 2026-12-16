module

public import HartshorneC.OddBertiniAvoidance
public import HartshorneC.OddAvoidance

/-! Simultaneous smoothness, ramification avoidance and point separation
from a dimension estimate for the locus of identified pairs. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem smooth_embedded_member (D : FamilyDivisors.{0,0}) [IsAlgClosed D.k]
    [SmoothOfRelativeDimension 2 D.toBase] [IsProper D.toBase]
    [NoetherianSpace D.universalDivisorScheme]
    [LocallyOfFinitePresentation D.universalFamilyMap]
    (hgen : D.Generates) (x : D.X)
    (Z : Set D.X) (hz : Z.Finite) (hzc : ∀ z ∈ Z, IsClosed ({z} : Set D.X))
    (hr : 3 ≤ Nat.card D.basisIndex)
    (hjet : ∀ z : D.X, IsClosed ({z} : Set D.X) → z ∉ Z → Function.Surjective (D.evalVector z))
    (F : D.X ⟶ P3 (.of D.k)) (hF : F ≫ structureMap (.of D.k) = D.toBase)
    (hbranch : SheafOfModules.supp (Limits.cokernel
      (projectionDifferential F (structureMap (.of D.k)))) ⊆ Z)
    {A P : Scheme}
    (a : A ⟶ Spec (.of D.k)) [LocallyOfFiniteType a] [NoetherianSpace A]
    (p : P ⟶ Spec (.of D.k)) [LocallyOfFiniteType p]
    (f : A ⟶ P) (hf : f ≫ p = a)
    (g : A ⟶ D.parameterBase) (hg : g ≫ (D.parameterBase ↘ Spec (.of D.k)) = a)
    {d : WithBot ℕ∞} (hd : d < (Nat.card D.basisIndex : WithBot ℕ∞))
    (hfib : ∀ y : A, IsClosed ({y} : Set A) →
      topologicalKrullDim (f.fiber (f y)) + topologicalKrullDimAt P (f y) ≤ d)
    (hbad : ∀ c : Fin (Module.finrank D.k D.V) → D.k,
      let I := D.divisor (∑ i, c i • D.basis i)
      ∀ u v : D.X, IsClosed ({u} : Set D.X) → IsClosed ({v} : Set D.X) →
        u ∈ I.support → v ∈ I.support → u ∉ Z → v ∉ Z → u ≠ v → F u = F v →
        ∃ (y : A) (q : Spec (.of D.k)), g y = D.parameterPoint c q) :
    ∃ c : Fin (Module.finrank D.k D.V) → D.k,
      let I := D.divisor (∑ i, c i • D.basis i)
      D.sectionOf (∑ i, c i • D.basis i) ≠ 0 ∧ Smooth (I.subschemeι ≫ D.toBase) ∧
        Disjoint (I.support : Set D.X) Z ∧ IsClosedImmersion (I.subschemeι ≫ F) := by
  obtain ⟨V,hv,havoid⟩ := exists_parameterOpen_avoiding_incidence D a p f hf g hg hd hfib
  obtain ⟨c,hc,ha,hne,hs⟩ := smooth_member_away D hgen x Z hz hzc hr hjet V hv
  let I := D.divisor (∑ i, c i • D.basis i)
  have hdis : Disjoint (I.support : Set D.X) Z := by
    apply Set.disjoint_left.mpr
    intro z h hz'
    obtain ⟨w,q,he,rfl⟩ := member_incidence D c z h
    exact ha w q he hz'
  have hm (u : I.subscheme) : I.subschemeι u ∈ (I.support : Set D.X) := by
    rw [← I.range_subschemeι]
    exact ⟨u,rfl⟩
  have hout (u : I.subscheme) := Set.disjoint_left.mp hdis (hm u)
  refine ⟨c,hne,hs,hdis,closed_projection_of_avoidance I.subschemeι F D.toBase hF
    (fun u h => hout u (hbranch h)) ?_⟩
  intro u hu v hv' he
  apply I.subschemeι.isClosedEmbedding.injective
  by_contra hdiff
  have hcl (z : I.subscheme) (hz : z ∈ closedPoints I.subscheme) :
      IsClosed ({I.subschemeι z} : Set D.X) := by
    simpa only [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap {z} (mem_closedPoints_iff.mp hz)
  obtain ⟨y,q,hy⟩ := hbad c _ _ (hcl u hu) (hcl v hv') (hm u) (hm v) (hout u) (hout v) hdiff he
  exact havoid y (by rw [hy]; exact hc q)

#print axioms smooth_embedded_member
end HartshorneC.OddSplit
