module

public import HartshorneC.CechObstruction

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open TopologicalSpace Opposite

namespace HartshorneC.Cech

universe u

variable {X : Scheme.{u}} {F G H : X.Modules}

def pair {U : X.Opens} (s : (sections U).obj F) (t : (sections U).obj G) :
    (sections U).obj (F ⊞ G) :=
  (sections U).map biprod.inl s + (sections U).map biprod.inr t

theorem pair_map {U : X.Opens} (f : H ⟶ F) (g : H ⟶ G) (s : (sections U).obj H) :
    pair ((sections U).map f s) ((sections U).map g s) =
      (sections U).map (biprod.lift f g) s := by
  rw [pair, biprod.lift_eq, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem pair_snd {U : X.Opens} (s : (sections U).obj F) (t : (sections U).obj G) :
    (sections U).map biprod.snd (pair s t) = t := by
  rw [pair, map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, biprod.inl_snd, biprod.inr_snd, CategoryTheory.Functor.map_id]
  exact zero_add _

theorem res_map {U V : X.Opens} (h : U ≤ V) (f : F ⟶ G) (s : (sections V).obj F) :
    (res h).app G ((sections V).map f s) = (sections U).map f ((res h).app F s) :=
  secRestrict_app_map _ _ _ _

variable {J : Type u} (V : J → X.Opens)

theorem diff_pair (s : ∀ a, (sections (V a)).obj F) (t : ∀ a, (sections (V a)).obj G)
    (a b : J) :
    diff V (fun i => pair (s i) (t i)) a b = pair (diff V s a b) (diff V t a b) := by
  unfold diff pair
  rw [map_add, map_add, map_sub, map_sub, res_map, res_map,
    res_map, res_map]
  abel

variable {L Z : X.Modules} (E : TwoExtension L Z)

/-- In an arbitrary open cover, suppose a cocycle of the middle-left term
maps to the differences of local sections of the middle-right term. The
resulting section of the right endpoint has zero composite boundary. -/
theorem boundary_zero_of_cocycle
    (hV : ⊤ ≤ iSup V)
    (q : ∀ a b, (sections (V a ⊓ V b)).obj E.B) (hq : Cocycle V E.B q)
    (d : ∀ a, (sections (V a)).obj E.D)
    (hd : ∀ a b, diff V d a b = (sections _).map (E.g ≫ E.h) (q a b))
    (s : (sections ⊤).obj Z)
    (hs : ∀ a, (res (le_top : V a ≤ ⊤)).app _ s = (sections _).map E.k (d a)) :
    E.boundary (Scheme.Modules.unitHomEquivTop Z s) = 0 := by
  let j := Injective.ι E.B
  have hp : ∃ w : ∀ a, (sections (V a)).obj (Injective.under E.B),
      ∀ a b, (sections _).map j (q a b) = diff V w a b :=
    @exists_primitive _ _ X.ringCatSheaf E.B (Injective.under E.B)
      (inferInstanceAs (Injective (Injective.under E.B))) j _ V q hq
  obtain ⟨w, hw⟩ := hp
  let v : ∀ i, (sections (V i)).obj (Injective.under E.B ⊞ E.D) :=
    fun i => pair (w i) (d i)
  have hc : ∀ a b, diff V v a b = (sections _).map (E.overlapMap j) (q a b) := by
    intro a b
    change diff V (fun i => pair (w i) (d i)) a b = _
    rw [diff_pair V w d a b, hd]
    have hw' : diff V w a b = (sections _).map j (q a b) := (hw a b).symm
    rw [hw', pair_map]
    rfl
  obtain ⟨z, hz⟩ := glue_mod_mono V hV (E.overlapMap j) v q hc
  have he : s = (sections ⊤).map (E.projection j) z := by
    apply eq_global V hV
    intro a
    rw [hs, res_map, hz, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      TwoExtension.projection_eq, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg (fun x => (sections (V a)).map E.k x) (pair_snd (w a) (d a))).symm
  rw [he, ← unitHom_natural]
  exact E.boundary_zero_of_projection j _

end HartshorneC.Cech
