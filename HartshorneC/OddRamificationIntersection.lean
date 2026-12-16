module
public import HartshorneC.OddRamificationOpen
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import StacksFrontier.Topology.Dimension.DimensionLEOne

/-! A smooth zero-dimensional second cut gives the reduced intersection
needed for the pencil calculation. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {X : Scheme.{0}}

theorem iterated_cut_iso (C D : X.IdealSheafData) :
    let E := D.comap C.subschemeι
    ∃ e : (C ⊔ D).subscheme ≅ E.subscheme,
      e.hom ≫ E.subschemeι ≫ C.subschemeι = (C ⊔ D).subschemeι := by
  let I := C ⊔ D
  let E := D.comap C.subschemeι
  let a := Scheme.IdealSheafData.inclusion (show C ≤ I from le_sup_left)
  let b := Scheme.IdealSheafData.inclusion (show D ≤ I from le_sup_right)
  have he : a ≫ C.subschemeι = b ≫ D.subschemeι := by simp [a,b]
  let e := pullback.lift a b he ≫ (D.comapIso C.subschemeι).inv
  have hw : e ≫ E.subschemeι ≫ C.subschemeι = I.subschemeι := by simp [e,E,a]
  have hle : I ≤ E.map C.subschemeι := sup_le
    (by simpa using Scheme.IdealSheafData.map_mono C.subschemeι (bot_le : ⊥ ≤ E))
    (D.le_map_comap C.subschemeι)
  let r := Scheme.IdealSheafData.subschemeMap E I C.subschemeι hle
  have hr : r ≫ I.subschemeι = E.subschemeι ≫ C.subschemeι :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  refine ⟨⟨e,r,?_,?_⟩,hw⟩
  · rw [← cancel_mono I.subschemeι, Category.assoc,hr,hw,Category.id_comp]
  · rw [← cancel_mono (E.subschemeι ≫ C.subschemeι), Category.assoc,hw,hr,Category.id_comp]

theorem reduced_of_iterated_cut {k : Type} [Field k] (f : X ⟶ Spec (.of k))
    (C D : X.IdealSheafData)
    (h : SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) :
    IsReduced (C ⊔ D).subscheme ∧ ∀ x ∈ (C ⊔ D).support, IsClosed ({x} : Set X) := by
  let I := C ⊔ D
  let E := D.comap C.subschemeι
  let g := E.subschemeι ≫ C.subschemeι ≫ f
  obtain ⟨e,he⟩ := iterated_cut_iso C D
  have : Smooth g := SmoothOfRelativeDimension.smooth 0 _
  have : IsReduced E.subscheme := isReduced_of_smooth g
  refine ⟨isReduced_of_smooth e.hom,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (show x ∈ Set.range I.subschemeι by rwa [I.range_subschemeι])
  have : Nonempty E.subscheme := ⟨e.hom y⟩
  have hd : topologicalKrullDim E.subscheme ≤ 0 := (smooth_dimension 0 g).le
  have hc := Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero hd (e.hom y)
  have hmap := (E.subschemeι ≫ C.subschemeι).isClosedEmbedding.isClosedMap _ hc
  rw [Set.image_singleton, ← Scheme.Hom.comp_apply, he] at hmap
  exact hmap

#print axioms reduced_of_iterated_cut
end HartshorneC.OddSplit
