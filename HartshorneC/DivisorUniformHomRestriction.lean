module

public import HartshorneC.DivisorUniformTwistedKernel
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules.Invertible (tensorModuleFunctor)

namespace HartshorneC

universe u

/-- The pullback of a section read as a morphism out of the structure sheaf
is the morphism associated to the pulled-back section. -/
theorem pullback_map_unitHomEquivTop {X Z : Scheme.{u}} (j : Z ⟶ X) (F : X.Modules)
    (s : Γ(F, ⊤)) :
    (Scheme.Modules.pullbackUnitIso j).hom ≫
        Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback j).obj F)
          (pullbackGlobalSections j F s) =
      (Scheme.Modules.pullback j).map (Scheme.Modules.unitHomEquivTop F s) := by
  let l := Scheme.Modules.pullback j
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  have h := Scheme.Modules.pullbackUnitIso_sections_naturality j F (l.obj F) (𝟙 _) s
  have hu : adj.homEquiv F (l.obj F) (𝟙 _) = adj.unit.app F := by
    rw [Adjunction.homEquiv_unit]
    exact (congrArg (fun t => adj.unit.app F ≫ t) ((Scheme.Modules.pushforward j).map_id _)).trans
      (Category.comp_id _)
  rw [show (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv F (l.obj F) (𝟙 _) =
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F from hu, Category.comp_id] at h
  have ht : (l.obj F).presheaf.map (eqToHom
      (by simp : (⊤ : Z.Opens) = j ⁻¹ᵁ (⊤ : X.Opens))).op = 𝟙 Γ(l.obj F, ⊤) := by simp
  rw [ht] at h
  rw [pullbackGlobalSections_eq_unit]
  exact h

/-- Restriction of morphisms from a line bundle is onto once restriction of
the sections of its inverse tensor the target is onto. -/
theorem surjective_pullback_hom_of_surjective_inverseTensor
    {X Z : Scheme.{u}} (j : Z ⟶ X) (N W L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (e : idealTensor N L ≅ X.unitModule)
    (h : Function.Surjective (pullbackGlobalSections j (idealTensor W L))) :
    Function.Surjective (fun t : N ⟶ W => (Scheme.Modules.pullback j).map t) := by
  let P := Scheme.Modules.pullback j
  let T := tensorModuleFunctor L
  let Lj := P.obj L
  let : SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property Lj :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback j L
  let Tj := tensorModuleFunctor Lj
  let Q : X.Modules := T.obj W
  let eT : T.obj N ≅ X.unitModule := e
  let U := Scheme.Modules.pullbackUnitIso j
  let c (B : X.Modules) : P.obj (T.obj B) ≅ Tj.obj (P.obj B) :=
    @asIso _ _ _ _ (Stacks.RingedSpace.comparison j.toLRSHom.toShHom B L)
      (Stacks.RingedSpace.comparison_isIso j.toLRSHom.toShHom B L)
  have hnat {A B : X.Modules} (t : A ⟶ B) :
      P.map (T.map t) ≫ (c B).hom = (c A).hom ≫ Tj.map (P.map t) := by
    let TX := Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
    let TZ := Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)
    have hmap : T.map t = TX.map ((t, 𝟙 L) : (_, _) ⟶ (_, _)) :=
      (Stacks.SheafOfModules.Tensor.sheafTensor_map_app X.sheaf t L).trans
        (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf t (𝟙 L)).symm
    have hmap' : Tj.map (P.map t) = TZ.map (((P.map t), 𝟙 Lj) : (_, _) ⟶ (_, _)) :=
      (Stacks.SheafOfModules.Tensor.sheafTensor_map_app Z.sheaf (P.map t) Lj).trans
        (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map Z.sheaf (P.map t) (𝟙 Lj)).symm
    refine (congrArg (fun v => P.map v ≫ (c B).hom) hmap).trans ?_
    refine ((Stacks.RingedSpace.comparisonNatTrans j.toLRSHom.toShHom).naturality
      ((t, 𝟙 L) : ((A, L) : _ × _) ⟶ (B, L))).trans ?_
    exact congrArg (fun v => (c A).hom ≫ v) (((congrArg (fun v => TZ.map
      (((P.map t), v) : (((P.obj A), Lj) : _ × _) ⟶ (P.obj B, Lj))) (P.map_id L))).trans hmap'.symm)
  intro t₀
  let z : Z.unitModule ⟶ P.obj Q := U.inv ≫ (P.mapIso eT).inv ≫ (c N).hom ≫ Tj.map t₀ ≫ (c W).inv
  have hQ : Function.Surjective (pullbackGlobalSections j Q) := h
  obtain ⟨s, hs⟩ := hQ ((Scheme.Modules.unitHomEquivTop (P.obj Q)).symm z)
  let t := T.preimage (eT.hom ≫ Scheme.Modules.unitHomEquivTop Q s)
  have ht : T.map t = eT.hom ≫ Scheme.Modules.unitHomEquivTop Q s := T.map_preimage _
  have hz : P.map (Scheme.Modules.unitHomEquivTop Q s) = U.hom ≫ z := by
    rw [← pullback_map_unitHomEquivTop j Q s, hs]
    exact congrArg (fun v => U.hom ≫ v) ((Scheme.Modules.unitHomEquivTop (P.obj Q)).apply_symm_apply z)
  refine ⟨t, Tj.map_injective ?_⟩
  apply (cancel_epi (c N).hom).mp
  rw [← hnat t, ht, P.map_comp, hz]
  change P.map eT.hom ≫ (U.hom ≫ U.inv ≫ (P.mapIso eT).inv ≫
    (c N).hom ≫ Tj.map t₀ ≫ (c W).inv) ≫ (c W).hom = _
  simp [Category.assoc]

end HartshorneC
