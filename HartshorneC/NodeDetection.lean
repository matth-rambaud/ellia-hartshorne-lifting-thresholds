module

public import HartshorneC.NodeBoundary
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Reduction of detection of the boundary to a local nonvanishing test,
an interpolation map, and the dimension of top Ext. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian Module

namespace HartshorneC

/-- Produce a spanning family in the target by interpolating data in an
auxiliary vector space. The vector space of coefficients may be infinite. -/
theorem surjective_of_local_detection {k U V W : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (ev : U →ₗ[k] V) (out : U →ₗ[k] W)
    (hs : Function.Surjective ev) (hd : finrank k W ≤ finrank k V)
    (detect : ∀ t, ev t ≠ 0 → out t ≠ 0) : Function.Surjective out := by
  obtain ⟨j, hj⟩ := ev.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have he (v : V) : ev (j v) = v := DFunLike.congr_fun hj v
  have hi : Function.Injective (out.comp j) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    exact detect (j v) (by rwa [he]) hv
  have heq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hd
  intro w
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi w
  exact ⟨j v, hv⟩

namespace TwoExtension

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    [Linear k C] {L Z O W : C} (E : TwoExtension L Z)

/-- Pushing out the extension by a coefficient is linear. -/
def pushoutLinear (k : Type*) [Field k] [Linear k C] (W : C) :
    (L ⟶ W) →ₗ[k] Ext.{w} Z W 2 where
  toFun t := E.yoneda.comp (Ext.mk₀ t) (add_zero 2)
  map_add' t t' := by rw [Ext.mk₀_add, Ext.comp_add]
  map_smul' r t := by rw [Ext.mk₀_smul, Ext.comp_smul]; rfl

/-- The nonzero pushout requirement is local. For the Koszul sequence
it follows by choosing a node where the coefficient is nonzero and
passing to its stalk. No global computation of sheaf Ext is required. -/
theorem zero_of_lift_of_interpolation
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [FiniteDimensional k (Ext.{w} Z W 2)]
    (ev : (L ⟶ W) →ₗ[k] V)
    (hs : Function.Surjective ev) (hd : finrank k (Ext.{w} Z W 2) ≤ finrank k V)
    (hlocal : ∀ t, ev t ≠ 0 → E.yoneda.comp (Ext.mk₀ t) (add_zero 2) ≠ 0)
    (hdual : ∀ s : O ⟶ Z, s ≠ 0 → ∃ b : Ext.{w} Z W 2,
      (Ext.mk₀ s).comp b (zero_add 2) ≠ 0)
    {F : TwoExtension L Z} (cmp : E.Comparison F) {s : O ⟶ Z} (c : Ext.{w} O F.B 1)
    (hc : (Ext.mk₀ s).comp F.first (zero_add 1) = c.comp (Ext.mk₀ F.g) (add_zero 1)) :
    s = 0 := by
  have surj := surjective_of_local_detection ev (E.pushoutLinear k W) hs hd hlocal
  apply E.zero_of_boundary_zero hdual surj
  rw [E.boundary_eq, E.yoneda_eq cmp, ← F.boundary_eq]
  exact F.boundary_zero_of_lift c hc

end TwoExtension
end HartshorneC
