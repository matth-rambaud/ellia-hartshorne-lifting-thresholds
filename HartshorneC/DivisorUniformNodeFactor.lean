module

public import HartshorneC.DivisorUniformNodeFrames
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct Stacks.ModuleStalk

namespace HartshorneC.BranchSheaf

universe u

/-- A coefficient of a morphism which becomes zero under pullback is killed
by the corresponding map on local rings. -/
theorem stalkCoefficient_stalkMap_eq_zero_of_pullback_map_eq_zero
    {X Z : Scheme.{u}} (j : Z ⟶ X) (z : Z) {N W : X.Modules} (t : N ⟶ W)
    (q : (stalkFunctor X (j z)).obj W ⟶ ModuleCat.of (X.presheaf.stalk (j z)) (X.presheaf.stalk (j z)))
    (v : (stalkFunctor X (j z)).obj N) (ht : (Scheme.Modules.pullback j).map t = 0) :
    (j.stalkMap z).hom (q ((stalkFunctor X (j z)).map t v)) = 0 := by
  let x := j z
  let R := X.presheaf.stalk x
  let A := Z.presheaf.stalk z
  let : Algebra R A := (j.stalkMap z).hom.toAlgebra
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  obtain ⟨U, hU, s, hv⟩ := N.presheaf.exists_germ_eq v
  have hz : t ≫ adj.unit.app W = 0 := by
    exact (adj.unit.naturality t).trans (by
      change adj.unit.app N ≫ (Scheme.Modules.pushforward j).map ((Scheme.Modules.pullback j).map t) = 0
      rw [ht, Functor.map_zero, comp_zero])
  have hs : (adj.unit.app W).val.app (op U) (t.val.app (op U) s) = 0 :=
    congrArg (fun (t' : N ⟶ (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj W)) =>
      t'.val.app (op U) s) hz
  have hg := Scheme.Modules.pullbackStalkEquiv_germ j W z U hU (t.val.app (op U) s)
  change _ = (1 : A) ⊗ₜ[R] (W.presheaf.germ U x hU (t.val.app (op U) s)) at hg
  let Wj : Z.Modules := (Scheme.Modules.pullback j).obj W
  let germ := Wj.presheaf.germ (j ⁻¹ᵁ U) z hU
  change (Scheme.Modules.pullbackStalkEquiv j W z)
    (germ ((adj.unit.app W).val.app (op U) (t.val.app (op U) s))) = _ at hg
  have hzero : germ (0 : Γ(Wj, j ⁻¹ᵁ U)) = 0 := germ.hom.map_zero
  have hgzero : (1 : A) ⊗ₜ[R] (W.presheaf.germ U x hU (t.val.app (op U) s)) = 0 :=
    hg.symm.trans ((congrArg (fun w => (Scheme.Modules.pullbackStalkEquiv j W z) (germ w)) hs).trans
      ((congrArg (fun (w : Wj.presheaf.stalk z) => (Scheme.Modules.pullbackStalkEquiv j W z) w)
        hzero).trans (map_zero _)))
  let c := Stacks.PullbackTensorIso.stalkRestrictEquiv (Z := X.toRingedSpace) (z := x) W
  let q' : (W.presheaf.stalk x : Type u) →ₗ[R] R := q.hom.comp c.symm.toLinearMap
  let f : A ⊗[R] (W.presheaf.stalk x : Type u) →ₗ[R] A :=
    (TensorProduct.rid R A).toLinearMap.comp (TensorProduct.map LinearMap.id q')
  have hq : (j.stalkMap z).hom (q (W.presheaf.germ U x hU (t.val.app (op U) s))) = 0 := by
    have he := congrArg f hgzero
    let m := W.presheaf.germ U x hU (t.val.app (op U) s)
    have hc : c.symm m = m := (c.symm_apply_eq).mpr rfl
    change f ((1 : A) ⊗ₜ[R] m) = f 0 at he
    have hcomp : q' m = q m := congrArg (fun z => q z) hc
    change (algebraMap R A) (q m) = 0
    simpa [f, hcomp, Algebra.smul_def] using he
  have hgerm := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf x
    (M := N) (N := W) t U hU s
  have hgv := (congrArg (fun w => (stalkFunctor X x).map t w) hv.symm).trans hgerm
  exact (congrArg (fun w => (j.stalkMap z).hom (q w)) hgv).trans hq

/-- A branch residue evaluation factors through restriction to any scheme
containing the node with its residue map. -/
theorem FramedNode.pushoutValue_eq_zero_of_pullback_map_eq_zero
    {X Z : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (.of k)}
    {A B M W : X.Modules} {a : A ⟶ M} {b : B ⟶ M} [Mono a] [Mono b]
    (j : Z ⟶ X) (z : Z) (fr : FramedNode p a b (j z))
    (ψ : Z.presheaf.stalk z →+* k) (hψ : ψ.comp (j.stalkMap z).hom = fr.residue)
    (t : pullback a b ⟶ W)
    (q : (stalkFunctor X (j z)).obj W ⟶ ModuleCat.of (X.presheaf.stalk (j z)) (X.presheaf.stalk (j z)))
    (ht : (Scheme.Modules.pullback j).map t = 0) : fr.pushoutValue t q = 0 := by
  let v : (stalkFunctor X (j z)).obj (pullback a b) :=
    fr.comparison.leftIso.inv (1 : X.presheaf.stalk (j z))
  have hz := stalkCoefficient_stalkMap_eq_zero_of_pullback_map_eq_zero j z t q v ht
  have h := congrArg (fun f' => f' (q ((stalkFunctor X (j z)).map t v))) hψ
  change fr.residue (q ((stalkFunctor X (j z)).map t v)) = 0
  exact h.symm.trans ((congrArg ψ hz).trans (map_zero ψ))

end HartshorneC.BranchSheaf
