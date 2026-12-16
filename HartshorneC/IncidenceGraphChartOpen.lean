module

public import HartshorneC.OddGraph
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Product chart opens and restriction of graph ideals. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HartshorneC.OddGraph (graph graph_fst graph_snd graph_fst_assoc graph_snd_assoc
  isClosedImmersion_graph)

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {X Y S U V : Scheme.{u}} (x : X ⟶ S) (y : Y ⟶ S) (i : U ⟶ X) (j : V ⟶ Y)

/-- The comparison from the product of two chart domains to the ambient product. -/
def productChartMap : pullback (i ≫ x) (j ≫ y) ⟶ pullback x y :=
  pullback.map _ _ _ _ i j (𝟙 S) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem productChartMap_fst : productChartMap x y i j ≫ pullback.fst x y =
    pullback.fst (i ≫ x) (j ≫ y) ≫ i := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem productChartMap_snd : productChartMap x y i j ≫ pullback.snd x y =
    pullback.snd (i ≫ x) (j ≫ y) ≫ j := pullback.lift_snd _ _ _

instance [IsOpenImmersion i] [IsOpenImmersion j] : IsOpenImmersion (productChartMap x y i j) := by
  unfold productChartMap
  infer_instance

/-- The image of the product chart is the intersection of the inverse images of its two
factor charts. -/
theorem productChartMap_opensRange [IsOpenImmersion i] [IsOpenImmersion j] :
    (productChartMap x y i j).opensRange =
      (pullback.fst x y ⁻¹ᵁ i.opensRange) ⊓ (pullback.snd x y ⁻¹ᵁ j.opensRange) := by
  let W := (pullback.fst x y ⁻¹ᵁ i.opensRange) ⊓ (pullback.snd x y ⁻¹ᵁ j.opensRange)
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨(pullback.fst (i ≫ x) (j ≫ y)) w, ?_⟩,
      ⟨(pullback.snd (i ≫ x) (j ≫ y)) w, ?_⟩⟩
    · rw [← Scheme.Hom.comp_apply, ← productChartMap_fst, Scheme.Hom.comp_apply]
    · rw [← Scheme.Hom.comp_apply, ← productChartMap_snd, Scheme.Hom.comp_apply]
  · intro hz
    have h₁ : Set.range (W.ι ≫ pullback.fst x y) ⊆ Set.range i := by
      rintro _ ⟨w, rfl⟩
      exact w.property.1
    have h₂ : Set.range (W.ι ≫ pullback.snd x y) ⊆ Set.range j := by
      rintro _ ⟨w, rfl⟩
      exact w.property.2
    let a := IsOpenImmersion.lift i (W.ι ≫ pullback.fst x y) h₁
    let b := IsOpenImmersion.lift j (W.ι ≫ pullback.snd x y) h₂
    have ha : a ≫ i = W.ι ≫ pullback.fst x y := IsOpenImmersion.lift_fac i _ h₁
    have hb : b ≫ j = W.ι ≫ pullback.snd x y := IsOpenImmersion.lift_fac j _ h₂
    let w := pullback.lift a b (show a ≫ (i ≫ x) = b ≫ (j ≫ y) by
      rw [← Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Category.assoc,
        pullback.condition])
    have he : w ≫ productChartMap x y i j = W.ι := by
      apply pullback.hom_ext
      · rw [Category.assoc, productChartMap_fst, ← Category.assoc, pullback.lift_fst, ha]
      · rw [Category.assoc, productChartMap_snd, ← Category.assoc, pullback.lift_snd, hb]
    exact ⟨w ⟨z, hz⟩, by rw [← Scheme.Hom.comp_apply, he]; rfl⟩

/-- Over an affine base the product of two affine chart domains gives an affine open. -/
def productAffineOpen [IsAffine S] [IsAffine U] [IsAffine V]
    [IsOpenImmersion i] [IsOpenImmersion j] : (pullback x y).affineOpens :=
  ⟨(productChartMap x y i j).opensRange, isAffineOpen_opensRange _⟩

variable {f : X ⟶ Y} {f' : U ⟶ V} (hf : f ≫ y = x) (hf' : f' ≫ (j ≫ y) = i ≫ x)
  (hcomp : f' ≫ j = i ≫ f)

include hcomp in
/-- If a map restricts between the chosen charts, the graph on the product chart is exactly
the restriction of the global graph. -/
theorem isPullback_graph_productChartMap [IsOpenImmersion i] [IsOpenImmersion j] :
    IsPullback (graph f' hf') i (productChartMap x y i j) (graph f hf) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc, hcomp]
  · intro Z r t _ he
    exact (cancel_mono i).mp he
  · intro Z r t ht
    have hfst : r ≫ pullback.fst (i ≫ x) (j ≫ y) ≫ i = t := by
      simpa only [Category.assoc, productChartMap_fst, graph_fst, Category.comp_id] using
        congrArg (fun m => m ≫ pullback.fst x y) ht
    have hsnd : r ≫ pullback.snd (i ≫ x) (j ≫ y) ≫ j = t ≫ f := by
      simpa only [Category.assoc, productChartMap_snd, graph_snd] using
        congrArg (fun m => m ≫ pullback.snd x y) ht
    refine ⟨r ≫ pullback.fst (i ≫ x) (j ≫ y), ?_, by simpa only [Category.assoc] using hfst⟩
    apply pullback.hom_ext
    · simp
    · apply (cancel_mono j).mp
      rw [Category.assoc, Category.assoc, graph_snd_assoc, hcomp, ← Category.assoc,
        Category.assoc r, hfst, Category.assoc, hsnd]

include hcomp in
/-- The graph ideal pulls back to the graph ideal on a product chart. -/
theorem comap_graph_ker_productChartMap [IsOpenImmersion i] [IsOpenImmersion j]
    [IsSeparated y] :
    (graph f hf).ker.comap (productChartMap x y i j) = (graph f' hf').ker := by
  have : IsClosedImmersion (graph f hf) := isClosedImmersion_graph f hf
  let hsq := isPullback_graph_productChartMap x y i j hf hf' hcomp
  rw [← hsq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _).symm

#print axioms productChartMap_opensRange
#print axioms comap_graph_ker_productChartMap

end HartshorneC.IncidenceGraphChart
