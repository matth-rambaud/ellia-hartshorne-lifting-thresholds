module

public import HartshorneC.Overlap
public import HartshorneC.CechPrimitive
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

/-! A cocycle lifting a branch discrepancy annihilates its node boundary.
The proof uses a flasque embedding and glues sections of one cokernel. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open TopologicalSpace Opposite

namespace HartshorneC.Cech

universe u

variable {X : Scheme.{u}} {F G H : X.Modules}

abbrev sections (U : X.Opens) : X.Modules ⥤ AddCommGrpCat.{u} :=
  secF X.ringCatSheaf U

abbrev res {U V : X.Opens} (h : U ≤ V) : sections V ⟶ sections U :=
  secRestrict X.ringCatSheaf h

theorem unitHom_natural (f : F ⟶ G) (s : (sections ⊤).obj F) :
    Scheme.Modules.unitHomEquivTop F s ≫ f =
      Scheme.Modules.unitHomEquivTop G ((sections ⊤).map f s) := by
  apply (SheafOfModules.unitHomEquiv G).injective
  change SheafOfModules.sectionsMap f
    (SheafOfModules.unitHomEquiv F (Scheme.Modules.unitHomEquivTop F s)) = _
  refine (congrArg (SheafOfModules.sectionsMap f)
    (Scheme.Modules.unitHomEquiv_unitHomEquivTop F s)).trans (Eq.trans ?_
      (Scheme.Modules.unitHomEquiv_unitHomEquivTop G ((sections ⊤).map f s)).symm)
  apply Subtype.ext
  funext U
  exact (congrArg (fun y => f.app U.unop y)
    (Scheme.Modules.sectionsTopEquiv_val F s U)).trans
      ((f.app_presheaf_map _ _).trans
        (Scheme.Modules.sectionsTopEquiv_val G ((sections ⊤).map f s) U).symm)

theorem unitHom_zero (F : X.Modules) : Scheme.Modules.unitHomEquivTop F 0 = 0 := by
  apply (SheafOfModules.unitHomEquiv F).injective
  rw [Scheme.Modules.unitHomEquiv_unitHomEquivTop]
  apply Subtype.ext
  funext U
  rw [Scheme.Modules.sectionsTopEquiv_val, map_zero]
  rfl

variable {J : Type u} (V : J → X.Opens)

def Cocycle (F : X.Modules) (q : ∀ a b, (sections (V a ⊓ V b)).obj F) : Prop :=
  ∀ a b c,
    (res (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) :
        V a ⊓ V b ⊓ V c ≤ V a ⊓ V b)).app _ (q a b) +
      (res (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        V a ⊓ V b ⊓ V c ≤ V b ⊓ V c)).app _ (q b c) =
    (res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        V a ⊓ V b ⊓ V c ≤ V a ⊓ V c)).app _ (q a c)

def diff {M : X.Modules} (v : ∀ a, (sections (V a)).obj M) (a b : J) :
    (sections (V a ⊓ V b)).obj M :=
  (res inf_le_left).app _ (v a) - (res inf_le_right).app _ (v b)

theorem diff_map (f : F ⟶ G) (v : ∀ a, (sections (V a)).obj F) (a b : J) :
    diff V (fun i => (sections (V i)).map f (v i)) a b =
      (sections _).map f (diff V v a b) := by
  unfold diff
  rw [map_sub]
  exact congrArg₂ (· - ·) (secRestrict_app_map _ _ _ _) (secRestrict_app_map _ _ _ _)

theorem glue (hV : ⊤ ≤ iSup V) {M : X.Modules}
    (v : ∀ a, (sections (V a)).obj M) (hv : ∀ a b, diff V v a b = 0) :
    ∃ z : (sections ⊤).obj M, ∀ a, (res (le_top : V a ≤ ⊤)).app _ z = v a :=
  (TopCat.Sheaf.existsUnique_gluing' (topSheaf X.ringCatSheaf M) V ⊤
    (fun _ => homOfLE le_top) hV v (fun a b => sub_eq_zero.mp (hv a b))).exists

theorem eq_global (hV : ⊤ ≤ iSup V) {M : X.Modules} (s t : (sections ⊤).obj M)
    (h : ∀ a, (res (le_top : V a ≤ ⊤)).app _ s = (res (le_top : V a ≤ ⊤)).app _ t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq' (topSheaf X.ringCatSheaf M) V ⊤
    (fun _ => homOfLE le_top) hV s t h

theorem glue_mod_mono (hV : ⊤ ≤ iSup V) (j : F ⟶ G)
    (w : ∀ a, (sections (V a)).obj G)
    (q : ∀ a b, (sections (V a ⊓ V b)).obj F)
    (hw : ∀ a b, diff V w a b = (sections _).map j (q a b)) :
    ∃ z : (sections ⊤).obj (cokernel j), ∀ a, (res (le_top : V a ≤ ⊤)).app _ z =
      (sections (V a)).map (cokernel.π j) (w a) := by
  apply glue V hV
  intro a b
  rw [diff_map, hw, ← ConcreteCategory.comp_apply, ← Functor.map_comp, cokernel.condition]
  rfl

end HartshorneC.Cech
