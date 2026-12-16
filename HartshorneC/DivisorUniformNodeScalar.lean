module

public import HartshorneC.DivisorUniformNodeTransport

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HartshorneC.BranchSheaf

universe u

/-- Multiply a sheaf morphism by a global function on its scheme. -/
def globalScalarHom {X : Scheme.{u}} {T W : X.Modules} (r : Γ(X, ⊤)) (t : T ⟶ W) : T ⟶ W :=
  t ≫ (Stacks.SheafOfModules.terminalSectionToEnd X.ringCatSheaf ⊤ isTerminalTop r).asHom.app W

/-- The stalk of a morphism scaled by a global function is scaled by the
germ of that function. -/
theorem stalk_map_global_smul_apply {X : Scheme.{u}} {T W : X.Modules} (p : X)
    (r : Γ(X, ⊤)) (t : T ⟶ W) (v : (stalkFunctor X p).obj T) :
    (stalkFunctor X p).map (globalScalarHom r t) v =
      (X.presheaf.germ ⊤ p trivial).hom r • (stalkFunctor X p).map t v := by
  let G := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf p
  let e := stalkRingComparison X p
  let v' : G.obj T := v
  change G.map (globalScalarHom r t) v' = e ((X.presheaf.germ ⊤ p trivial).hom r) • G.map t v'
  obtain ⟨U, hU, s, hv⟩ := T.presheaf.exists_germ_eq v'
  rw [← hv]
  let b := X.presheaf.map (homOfLE (le_top (a := U))).op r
  have hg := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf p
    (M := T) (N := W) (globalScalarHom r t) U hU s
  have hgt := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf p
    (M := T) (N := W) t U hU s
  have hl : (globalScalarHom r t).val.app (op U) s = b • t.val.app (op U) s := rfl
  have hs := PresheafOfModules.germ_ringCat_smul W.val p U hU b (t.val.app (op U) s)
  have hr : TopCat.Presheaf.germ (C := RingCat.{u}) X.ringCatSheaf.obj U p hU b =
      e ((X.presheaf.germ ⊤ p trivial).hom r) := by
    have he := Stacks.PullbackTensorIso.stalkRingEquiv_germ X.toRingedSpace p U hU b
    refine he.symm.trans (congrArg e ?_)
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) p hU r
  refine hg.trans ((congrArg (W.presheaf.germ U p hU) hl).trans (hs.trans ?_))
  let z' : G.obj W := W.presheaf.germ U p hU (t.val.app (op U) s)
  exact (congrArg (fun c : (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj p) => c • z') hr).trans
    (congrArg (fun z : G.obj W => e ((X.presheaf.germ ⊤ p trivial).hom r) • z) hgt.symm)

/-- The coefficient of an isomorphism between two free rank-one stalks is a unit. -/
theorem isUnit_coefficientInFrame_of_isIso {R : Type u} [CommRing R]
    {N W : ModuleCat.{u} R} (e : N ≅ ModuleCat.of R R)
    (t : N ≅ W) (q : W ≅ ModuleCat.of R R) : IsUnit (coefficientInFrame e t.hom q.hom) := by
  let d := e.symm ≪≫ t ≪≫ q
  have hd : d.hom (d.inv (1 : R)) = 1 := ConcreteCategory.congr_hom d.inv_hom_id (1 : R)
  have hs := d.hom.hom.map_smul (d.inv (1 : R)) (1 : R)
  change d.hom (d.inv (1 : R) * 1) = d.inv (1 : R) * d.hom 1 at hs
  rw [mul_one, hd] at hs
  exact isUnit_iff_exists_inv.mpr ⟨d.inv 1, (mul_comm _ _).trans hs.symm⟩

end HartshorneC.BranchSheaf
