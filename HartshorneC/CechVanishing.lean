module

public import HartshorneC.CechBoundary
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! A direct degree-one Čech vanishing criterion, without affine cover
or separation hypotheses. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open TopologicalSpace Opposite

namespace HartshorneC.Cech

universe u

variable {X : Scheme.{u}} {F G : X.Modules}

theorem mono_sections (j : F ⟶ G) [Mono j] (U : X.Opens) :
    Function.Injective ((sections U).map j) := by
  let R := X.ringCatSheaf.obj.obj (op U)
  let E : X.Modules ⥤ ModuleCat R := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let : PreservesFiniteLimits E := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  exact (ModuleCat.mono_iff_injective (E.map j)).mp inferInstance

theorem kernel_lift (j : F ⟶ G) [Mono j] (U : X.Opens)
    (s : (sections U).obj G) (hs : (sections U).map (cokernel.π j) s = 0) :
    ∃ z : (sections U).obj F, (sections U).map j z = s := by
  let R := X.ringCatSheaf.obj.obj (op U)
  let E : X.Modules ⥤ ModuleCat R := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let : E.PreservesZeroMorphisms :=
    ⟨fun _ _ => rfl⟩
  let : PreservesFiniteLimits E := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  let K := KernelFork.ofι j (cokernel.condition j)
  have hK : IsLimit K :=
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ (cokernel.condition j))
      (cokernelIsCokernel j)).fIsKernel
  have hEK := K.mapIsLimit hK E
  let sM : E.obj G := s
  let shom : ModuleCat.of R R ⟶ E.obj G := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ sM)
  have hshom : shom ≫ E.map (cokernel.π j) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (E.map (cokernel.π j)).hom (a • sM) = 0
    rw [map_smul, show (E.map (cokernel.π j)).hom sM = 0 from hs, smul_zero]
  let k := KernelFork.ofι shom hshom
  let z := hEK.lift k (1 : R)
  refine ⟨z, ?_⟩
  have hfac := hEK.fac k WalkingParallelPair.zero
  have hval := congrArg (fun f => f (1 : R)) hfac
  change E.map j z = shom (1 : R) at hval
  exact hval.trans (one_smul R sM)

theorem surjective_cokernel_of_ext_one (j : F ⟶ G) [Mono j]
    (hv : Subsingleton (Ext.{u} X.unitModule F 1)) :
    Function.Surjective ((sections ⊤).map (cokernel.π j)) := by
  intro s
  let S := ShortComplex.mk _ _ (cokernel.condition j)
  have hs : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
      (cokernelIsCokernel _)) (inferInstanceAs (Mono j)) (inferInstanceAs (Epi (cokernel.π j)))
  let a := Scheme.Modules.unitHomEquivTop (cokernel j) s
  have hz : (Ext.mk₀ a).comp hs.extClass (zero_add 1) = 0 :=
    @Subsingleton.elim (Ext.{u} X.unitModule F 1) hv _ _
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X.unitModule hs (Ext.mk₀ a) (zero_add 1) hz
  obtain ⟨w, hw⟩ := (Ext.mk₀_bijective _ _).surjective b
  obtain ⟨z, hz'⟩ := (Scheme.Modules.unitHomEquivTop G).surjective w
  refine ⟨z, (Scheme.Modules.unitHomEquivTop (cokernel j)).injective ?_⟩
  refine (unitHom_natural (cokernel.π j) z).symm.trans ?_
  rw [hz']
  apply (Ext.mk₀_bijective _ _).injective
  rw [← Ext.mk₀_comp_mk₀, hw]
  exact hb

/-- A cocycle is a coboundary if H¹ vanishes. The cover need not be acyclic. -/
theorem exists_correction_of_ext_one {J : Type u} (V : J → X.Opens)
    (hV : ⊤ ≤ iSup V) (hv : Subsingleton (Ext.{u} X.unitModule F 1))
    (q : ∀ a b, (sections (V a ⊓ V b)).obj F) (hq : Cocycle V F q) :
    ∃ η : ∀ a, (sections (V a)).obj F, ∀ a b, diff V η a b = q a b := by
  let j := Injective.ι F
  have hp : ∃ w : ∀ a, (sections (V a)).obj (Injective.under F),
      ∀ a b, (sections _).map j (q a b) = diff V w a b :=
    @exists_primitive _ _ X.ringCatSheaf F (Injective.under F)
      (inferInstanceAs (Injective (Injective.under F))) j _ V q hq
  obtain ⟨w, hw⟩ := hp
  obtain ⟨z, hz⟩ := glue_mod_mono V hV j w q (fun a b => (hw a b).symm)
  obtain ⟨s, hs⟩ := surjective_cokernel_of_ext_one j hv z
  let r (a : J) := (res (le_top : V a ≤ ⊤)).app _ s
  have lift (a : J) : ∃ y : (sections (V a)).obj F,
      (sections _).map j y = w a - r a := by
    apply kernel_lift
    rw [map_sub, ← hz, ← hs, res_map]
    exact sub_self _
  choose η hη using lift
  refine ⟨η, fun a b => ?_⟩
  apply mono_sections j
  rw [← diff_map, hw]
  unfold diff
  simp only [hη, map_sub]
  have hr : (res (inf_le_left : V a ⊓ V b ≤ V a)).app _ (r a) =
      (res (inf_le_right : V a ⊓ V b ≤ V b)).app _ (r b) :=
    (secRestrict_app_comp X.ringCatSheaf inf_le_left le_top _ s).trans
      (secRestrict_app_comp X.ringCatSheaf inf_le_right le_top _ s).symm
  rw [hr]
  abel

end HartshorneC.Cech
