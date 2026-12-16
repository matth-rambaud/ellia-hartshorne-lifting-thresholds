module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.IsomorphismOnFibre

/-!
# Flat lifts of a graph

Over a one-point Noetherian base, a flat closed lift of the graph of a
morphism between proper schemes determines a lift of that morphism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.OddGraph

universe u

variable {S : Scheme.{u}} {X Y : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}

/-- The graph of a morphism over a common base. -/
def graph (f : X ⟶ Y) (hf : f ≫ y = x) : X ⟶ pullback x y :=
  pullback.lift (𝟙 X) f (by simpa only [Category.id_comp] using hf.symm)

@[reassoc (attr := simp)]
theorem graph_fst (f : X ⟶ Y) (hf : f ≫ y = x) :
    graph f hf ≫ pullback.fst x y = 𝟙 X :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem graph_snd (f : X ⟶ Y) (hf : f ≫ y = x) :
    graph f hf ≫ pullback.snd x y = f :=
  pullback.lift_snd _ _ _

theorem isClosedImmersion_graph (f : X ⟶ Y) (hf : f ≫ y = x) [IsSeparated y] :
    IsClosedImmersion (graph f hf) := by
  let : IsClosedImmersion (graph f hf ≫ pullback.fst x y) := by
    rw [graph_fst]
    infer_instance
  exact IsClosedImmersion.of_comp (graph f hf) (pullback.fst x y)

private theorem isIso_of_isIso_overPullback {T : Scheme.{u}} (q : T ⟶ S) [IsIso q]
    {A B : Over S} (p : A ⟶ B) (h : IsIso ((Over.pullback q).map p).left) :
    IsIso p.left := by
  have hiso : IsIso (((Over.pullback q).map p).left ≫ pullback.fst B.hom q) := by
    let : IsIso ((Over.pullback q).map p).left := h
    infer_instance
  rw [overPullback_map_left_fst] at hiso
  exact (isIso_comp_left_iff _ _).mp hiso

private theorem isIso_overPullback_of_isIso_comp {T U : Scheme.{u}} (e : T ⟶ U) [IsIso e]
    (q : U ⟶ S) {A B : Over S} (p : A ⟶ B)
    (h : IsIso ((Over.pullback (e ≫ q)).map p).left) :
    IsIso ((Over.pullback q).map p).left :=
  isIso_of_isIso_overPullback e ((Over.pullback q).map p)
    ((overPullback_map_comp_iff (.isomorphisms Scheme.{u}) q e p).mp h)

/-- A morphism over a one-point Noetherian scheme is an isomorphism if its
source is flat over the base, both schemes are proper over the base, and
its pullback along a closed immersion from the spectrum of a field is an
isomorphism. -/
theorem isIso_of_isIso_overPullback_field [IsNoetherian S] [Subsingleton S]
    {k : Type u} [Field k] (b : Spec (CommRingCat.of k) ⟶ S) [IsClosedImmersion b]
    {A B : Over S} (p : A ⟶ B) [IsProper A.hom] [IsProper B.hom] [Flat A.hom]
    (h : IsIso ((Over.pullback b).map p).left) : IsIso p.left := by
  let s := b (IsLocalRing.closedPoint k)
  let q := S.fromSpecResidueField s
  let e := Spec.map (S.descResidueField (Scheme.stalkClosedPointTo b))
  have he : e ≫ q = b := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k S b
  let : IsClosedImmersion q := isClosed_singleton_iff_isClosedImmersion.mp (by
    have hs : ({s} : Set S) = Set.univ := Set.eq_univ_of_forall fun t =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim t s)
    rw [hs]
    exact isClosed_univ)
  let : IsClosedImmersion (e ≫ q) := by rw [he]; infer_instance
  let : IsClosedImmersion e := IsClosedImmersion.of_comp_isClosedImmersion e q
  let : Surjective e := ⟨fun t => ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
  let : IsIso e := isIso_of_isClosedImmersion_of_surjective e
  let : IsIso ((Over.pullback q).map p).left :=
    isIso_overPullback_of_isIso_comp e q p (by rw [he]; exact h)
  obtain ⟨U, hsU, hU⟩ := exists_isIso_baseChange_of_isIso_fiber p s
  let : Surjective U.ι := ⟨fun t => ⟨⟨t, Subsingleton.elim s t ▸ hsU⟩, rfl⟩⟩
  let : IsIso U.ι := (isIso_iff_isOpenImmersion_and_surjective U.ι).mpr
    ⟨inferInstance, inferInstance⟩
  exact isIso_of_isIso_overPullback U.ι p hU

/-- A flat closed subscheme of a product whose special fibre projects
isomorphically to the first factor also projects isomorphically to it
over the one-point base. -/
theorem isIso_fst_of_flat_lift [IsNoetherian S] [Subsingleton S]
    {k : Type u} [Field k] (b : Spec (CommRingCat.of k) ⟶ S) [IsClosedImmersion b]
    [IsProper x] [IsProper y] {X₀ Z : Scheme.{u}} {x₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {jX : X₀ ⟶ X} (hX : IsPullback jX x₀ x b) (i : Z ⟶ pullback x y) [IsClosedImmersion i]
    [Flat (i ≫ pullback.fst x y ≫ x)] {j : X₀ ⟶ Z}
    (hZ : IsPullback j x₀ (i ≫ pullback.fst x y ≫ x) b)
    (hfst : j ≫ i ≫ pullback.fst x y = jX) :
    IsIso (i ≫ pullback.fst x y) := by
  let A := Over.mk (i ≫ pullback.fst x y ≫ x)
  let B := Over.mk x
  let π : A ⟶ B := Over.homMk (i ≫ pullback.fst x y) (Category.assoc _ _ _)
  let : IsProper A.hom := by dsimp [A]; infer_instance
  let : IsProper B.hom := by dsimp [B]; infer_instance
  let : Flat A.hom := by dsimp [A]; infer_instance
  let a := hZ.isoPullback.hom
  let d := hX.isoPullback.hom
  have hmap : a ≫ ((Over.pullback b).map π).left = d := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, overPullback_map_left_fst, ← Category.assoc]
      change (hZ.isoPullback.hom ≫ pullback.fst _ _) ≫ (i ≫ pullback.fst x y) =
        hX.isoPullback.hom ≫ pullback.fst _ _
      rwa [hZ.isoPullback_hom_fst, hX.isoPullback_hom_fst]
    · rw [Category.assoc, overPullback_map_left_snd]
      change hZ.isoPullback.hom ≫ pullback.snd _ _ = hX.isoPullback.hom ≫ pullback.snd _ _
      rw [hZ.isoPullback_hom_snd, hX.isoPullback_hom_snd]
  have hi : IsIso (a ≫ ((Over.pullback b).map π).left) := hmap ▸ inferInstanceAs (IsIso d)
  let : IsIso a := inferInstanceAs (IsIso hZ.isoPullback.hom)
  exact isIso_of_isIso_overPullback_field b π ((isIso_comp_left_iff _ _).mp hi)

/-- The inverse of the first projection of a flat graph lift followed by
its second projection is a lift of the special-fibre morphism. -/
theorem exists_morphism_of_flat_graph_lift [IsNoetherian S] [Subsingleton S]
    {k : Type u} [Field k] (b : Spec (CommRingCat.of k) ⟶ S) [IsClosedImmersion b]
    [IsProper x] [IsProper y] {X₀ Y₀ Z : Scheme.{u}} {x₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {jX : X₀ ⟶ X} {jY : Y₀ ⟶ Y} (hX : IsPullback jX x₀ x b)
    (f : X₀ ⟶ Y₀) (i : Z ⟶ pullback x y) [IsClosedImmersion i]
    [Flat (i ≫ pullback.fst x y ≫ x)] {j : X₀ ⟶ Z}
    (hZ : IsPullback j x₀ (i ≫ pullback.fst x y ≫ x) b)
    (hfst : j ≫ i ≫ pullback.fst x y = jX)
    (hsnd : j ≫ i ≫ pullback.snd x y = f ≫ jY) :
    ∃ F : X ⟶ Y, F ≫ y = x ∧ jX ≫ F = f ≫ jY := by
  let π := i ≫ pullback.fst x y
  let : IsIso π := isIso_fst_of_flat_lift b hX i hZ hfst
  refine ⟨inv π ≫ i ≫ pullback.snd x y, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc i,
      ← Category.assoc (inv π), IsIso.inv_hom_id, Category.id_comp]
  · have hj : jX ≫ inv π = j := by
      rw [← hfst]
      change (j ≫ π) ≫ inv π = j
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rwa [← Category.assoc, hj]

#print axioms isIso_of_isIso_overPullback_field
#print axioms isIso_fst_of_flat_lift
#print axioms exists_morphism_of_flat_graph_lift

end HartshorneC.OddGraph
