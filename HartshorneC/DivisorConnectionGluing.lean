module

public import StacksFrontier.AlgebraicGeometry.DeRham.StructureSheafConnection
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Gluing connections on a scheme

A connection on each member of an open cover gives a connection on the
ambient sheaf of modules when the local operators agree on overlaps. The
operators and their target here use the standard `ModuleConnection` API.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

namespace HartshorneC.DivisorConnection

universe u v

set_option backward.isDefEq.respectTransparency false

variable {Y S : Scheme.{u}} (f : Y ⟶ S) (F : Y.Modules)

/-- Restrict a module section along an inclusion of opens. -/
abbrev restrictSection (M : Y.Modules) {V W : Y.Opens} (h : W ≤ V) (s : M.val.obj (op V)) :
    M.val.obj (op W) := M.val.map (homOfLE h).op s

/-- Restrict a function along an inclusion of opens. -/
abbrev restrictFunction {V W : Y.Opens} (h : W ≤ V) (s : Γ(Y, V)) : Γ(Y, W) :=
  Y.presheaf.map (homOfLE h).op s

@[simp] theorem restrictSection_refl (M : Y.Modules) {V : Y.Opens} (s : M.val.obj (op V)) :
    restrictSection M (le_refl V) s = s := by
  let t : M.presheaf.obj (op V) := s
  change M.presheaf.map (homOfLE (le_refl V)).op t = t
  rw [Subsingleton.elim (homOfLE (le_refl V)) (𝟙 V), op_id]
  have h := M.presheaf.map_id (op V)
  exact congrArg (fun m : M.presheaf.obj (op V) ⟶ M.presheaf.obj (op V) => m t) h

theorem restrictSection_trans (M : Y.Modules) {V W Z : Y.Opens} (h : W ≤ V) (h' : Z ≤ W)
    (s : M.val.obj (op V)) :
    restrictSection M h' (restrictSection M h s) = restrictSection M (h'.trans h) s := by
  change M.presheaf.map _ (M.presheaf.map _ _) = M.presheaf.map _ _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem restrictSection_smul (M : Y.Modules) {V W : Y.Opens} (h : W ≤ V) (b : Γ(Y, V))
    (s : M.val.obj (op V)) : restrictSection M h (b • s) =
      restrictFunction h b • restrictSection M h s :=
  Scheme.Modules.map_smul M (homOfLE h) b s

@[simp] theorem restrictSection_add (M : Y.Modules) {V W : Y.Opens} (h : W ≤ V)
    (s t : M.val.obj (op V)) : restrictSection M h (s + t) =
      restrictSection M h s + restrictSection M h t := by
  let s' : M.presheaf.obj (op V) := s
  let t' : M.presheaf.obj (op V) := t
  exact ((M.presheaf.map (homOfLE h).op).hom).map_add s' t'

local notation "Ω" => relativeDifferentials f
local notation "T" => moduleConnectionTarget f F
local notation "δ" => universalRelativeDerivation f

/-- The restriction-compatible connection operators on the subopens of one
open of `Y`, taking values in the ambient connection target. -/
structure LocalModuleConnection (U : Y.Opens) where
  d (V : Y.Opens) (hV : V ≤ U) : F.val.obj (op V) →+ (T).val.obj (op V)
  restrict_d {V W : Y.Opens} (hV : V ≤ U) (h : W ≤ V) (s : F.val.obj (op V)) :
    restrictSection T h (d V hV s) = d W (h.trans hV) (restrictSection F h s)
  leibniz (V : Y.Opens) (hV : V ≤ U) (b : Γ(Y, V)) (s : F.val.obj (op V)) :
    d V hV (b • s) = b • d V hV s + connectionTmul f F (op V) s ((δ).d b)

section Gluing

variable {ι : Type v} (U : ι → Y.Opens) (hcover : iSup U = ⊤)
  (nabla : ∀ i, LocalModuleConnection f F (U i))
  (agree : ∀ i j (V : Y.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (s : F.val.obj (op V)),
    (nabla i).d V hi s = (nabla j).d V hj s)

private abbrev outputSheaf : TopCat.Sheaf AddCommGrpCat.{u} Y.carrier :=
  (SheafOfModules.toSheaf Y.ringCatSheaf).obj T

include hcover in
private theorem cutCover (V : Y.Opens) : V ≤ ⨆ i, V ⊓ U i := by
  rw [← inf_iSup_eq, hcover, inf_top_eq]

include hcover agree in
/-- Existence and uniqueness of the gluing of the local operators on a
given section. -/
theorem existsUnique_gluedValue (V : Y.Opens) (s : F.val.obj (op V)) :
    ∃! t : (T).val.obj (op V), ∀ i,
      restrictSection T (inf_le_left : V ⊓ U i ≤ V) t =
        (nabla i).d (V ⊓ U i) inf_le_right (restrictSection F inf_le_left s) := by
  let cover : ι → Y.Opens := fun i => V ⊓ U i
  let value := fun i => (nabla i).d (cover i) inf_le_right (restrictSection F inf_le_left s)
  have compatible : TopCat.Presheaf.IsCompatible (outputSheaf f F).obj cover value := by
    intro i j
    change restrictSection T inf_le_left (value i) = restrictSection T inf_le_right (value j)
    dsimp only [value]
    rw [(nabla i).restrict_d, (nabla j).restrict_d, restrictSection_trans, restrictSection_trans]
    exact agree i j _ _ _ _
  exact (outputSheaf f F).existsUnique_gluing' cover V (fun _ => homOfLE inf_le_left)
    (cutCover U hcover V) value compatible

include hcover agree

/-- The unique section obtained by gluing the local values of the connection. -/
def gluedConnectionValue (V : Y.Opens) (s : F.val.obj (op V)) : (T).val.obj (op V) :=
  (existsUnique_gluedValue f F U hcover nabla agree V s).exists.choose

private theorem restrict_gluedValue (V W : Y.Opens) (hW : W ≤ V) (i : ι) (hi : W ≤ U i)
    (s : F.val.obj (op V)) :
    restrictSection T hW (gluedConnectionValue f F U hcover nabla agree V s) =
      (nabla i).d W hi (restrictSection F hW s) := by
  have h := (existsUnique_gluedValue f F U hcover nabla agree V s).exists.choose_spec i
  change restrictSection T (inf_le_left : V ⊓ U i ≤ V)
    (gluedConnectionValue f F U hcover nabla agree V s) = _ at h
  have hcut : W ≤ V ⊓ U i := le_inf hW hi
  rw [← restrictSection_trans T inf_le_left hcut, h, (nabla i).restrict_d, restrictSection_trans]

omit agree in
private theorem section_ext_on_cover {V : Y.Opens} (s t : (T).val.obj (op V))
    (h : ∀ i, restrictSection T (inf_le_left : V ⊓ U i ≤ V) s =
      restrictSection T (inf_le_left : V ⊓ U i ≤ V) t) : s = t :=
  (outputSheaf f F).eq_of_locally_eq' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left)
    (cutCover U hcover V) s t h

/-- The additive map on sections induced by gluing the local connection maps. -/
def gluedConnectionMap (V : Y.Opens) : F.val.obj (op V) →+ (T).val.obj (op V) where
  toFun := gluedConnectionValue f F U hcover nabla agree V
  map_zero' := by
    apply section_ext_on_cover f F U hcover
    intro i
    rw [restrict_gluedValue f F U hcover nabla agree _ _ _ i inf_le_right]
    simp
  map_add' s t := by
    apply section_ext_on_cover f F U hcover
    intro i
    simp only [map_add, restrict_gluedValue f F U hcover nabla agree _ _ _ i inf_le_right]

/-- Local connections which agree on the overlaps glue to a connection on
the ambient sheaf, with the original relative differentials and tensor target. -/
def glueModuleConnection : ModuleConnection f F where
  d V := gluedConnectionMap f F U hcover nabla agree V.unop
  d_restrict {V W} k s := by
    change restrictSection T k.unop.le (gluedConnectionValue f F U hcover nabla agree V.unop s) =
      gluedConnectionValue f F U hcover nabla agree W.unop (restrictSection F k.unop.le s)
    apply section_ext_on_cover f F U hcover
    intro i
    rw [restrictSection_trans, restrict_gluedValue f F U hcover nabla agree _ _ _ i inf_le_right,
      restrict_gluedValue f F U hcover nabla agree _ _ _ i inf_le_right, restrictSection_trans]
  leibniz V b s := by
    obtain ⟨V⟩ := V
    change gluedConnectionValue f F U hcover nabla agree V (b • s) =
      b • gluedConnectionValue f F U hcover nabla agree V s + connectionTmul f F (op V) s ((δ).d b)
    apply section_ext_on_cover f F U hcover
    intro i
    let h : V ⊓ U i ≤ V := inf_le_left
    have hd : restrictSection Ω h ((δ).d b) = (δ).d (restrictFunction h b) :=
      ((δ).d_map (homOfLE h).op b).symm
    have ht : restrictSection T h (connectionTmul f F (op V) s ((δ).d b)) =
        connectionTmul f F (op (V ⊓ U i)) (restrictSection F h s) (restrictSection Ω h ((δ).d b)) :=
      connectionTmul_restrict f F (homOfLE h).op s ((δ).d b)
    rw [restrict_gluedValue f F U hcover nabla agree _ _ h i inf_le_right, restrictSection_add T h,
      restrictSection_smul F h b s, restrictSection_smul T h b _,
      restrict_gluedValue f F U hcover nabla agree _ _ h i inf_le_right, ht, hd, (nabla i).leibniz]

/-- The glued operator on any open contained in a member of the cover is the
operator of that member. -/
theorem glueModuleConnection_d (i : ι) (V : Y.Opens) (hi : V ≤ U i) (s : F.val.obj (op V)) :
    (glueModuleConnection f F U hcover nabla agree).d (op V) s = (nabla i).d V hi s := by
  change gluedConnectionValue f F U hcover nabla agree V s = _
  have h := restrict_gluedValue f F U hcover nabla agree V V le_rfl i hi s
  simpa only [restrictSection_refl] using h

end Gluing

#print axioms glueModuleConnection
#print axioms glueModuleConnection_d

end HartshorneC.DivisorConnection
