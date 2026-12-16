module
public import HartshorneC.OddPairEvaluation
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini Stacks.LinearSubspace Stacks.Ample
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem pair_surj {k ι : Type} [Field k] [Fintype ι] (a b : ι → k)
    (u v : ι → k) (ha : (∑ i, a i * u i) ≠ 0) (hb : (∑ i, b i * u i) = 0)
    (hc : (∑ i, a i * v i) = 0) (hd : (∑ i, b i * v i) ≠ 0) :
    Function.Surjective (coeffMap (fun i => ![a i, b i])) := by
  intro w
  refine ⟨(w 0 / (∑ i, a i * u i)) • u + (w 1 / (∑ i, b i * v i)) • v, ?_⟩
  rw [map_add, map_smul, map_smul]
  ext j
  fin_cases j <;> simp [coeffMap, hb, hc, div_mul_cancel₀ _ ha, div_mul_cancel₀ _ hd]

theorem rank_of_separation (D : FamilyDivisors.{0,0}) [IsAlgClosed D.k]
    [LocallyOfFiniteType D.toBase] [IsInvertibleModule D.X D.L]
    (x y : D.X) (hx : IsClosed ({x} : Set D.X)) (hy : IsClosed ({y} : Set D.X))
    (h : ∃ v : D.V, x ∉ nonvanishingLocus D.L (D.sectionOf v) ∧
      y ∈ nonvanishingLocus D.L (D.sectionOf v))
    (g : ∃ u : D.V, y ∉ nonvanishingLocus D.L (D.sectionOf u) ∧
      x ∈ nonvanishingLocus D.L (D.sectionOf u)) :
    ∃ (E : EvalChart D x) (G : EvalChart D y),
      Function.Surjective (coeffMap (fun i => ![E.row i,G.row i])) := by
  obtain ⟨E,hE⟩ := affine_evalChart D x hx
  obtain ⟨G,hG⟩ := affine_evalChart D y hy
  obtain ⟨v,hxv,hyv⟩ := h
  obtain ⟨u,hyu,hxu⟩ := g
  simp only [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme, not_not] at hxv hyv hyu hxu
  exact ⟨E,G,pair_surj E.row G.row (fun i => D.basis.repr u i.down)
    (fun i => D.basis.repr v i.down) (mt (E.mem u).mpr hxu) ((G.mem u).mp hyu)
      ((E.mem v).mp hxv) (mt (G.mem v).mpr hyv)⟩

#print axioms rank_of_separation
end HartshorneC.OddSplit
