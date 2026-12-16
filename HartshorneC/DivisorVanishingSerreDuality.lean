module

public import HartshorneC.DivisorVanishingFibre
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.Cohomology
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace HartshorneC

universe u v

/-- Over a field the vanishing of the linear dual forces that of the vector space. -/
theorem subsingleton_of_dual {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    (h : Subsingleton (V →ₗ[k] k)) : Subsingleton V := by
  have hz (x : V) : x = 0 := by
    by_contra hx
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hx
    exact hf (by rw [h.elim f 0]; rfl)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Vanishing of cohomology over the base field gives the equivalent vanishing
of Ext out of the structure sheaf. -/
theorem subsingleton_ext_unit_of_cohomologyOverField {k : Type u} [Field k] {X : Scheme.{u}}
    [HasExt.{u} X.Modules] (f : X ⟶ Spec (.of k)) (F : X.Modules) (j : ℕ)
    (h : Subsingleton (cohomologyOverField k f F j)) :
    Subsingleton (Ext.{u} X.unitModule F j) := by
  apply (subsingleton_ext_unit_iff_isZero_derived_sections X F j).mpr
  exact ModuleCat.isZero_iff_subsingleton.mpr h

/-- Apply degree-one Serre duality using the duality bijection. This separates
the extraction of vanishing from the choice of dualizing module. -/
theorem subsingleton_ext_unit_of_serreDual {k : Type u} [Field k] {X : Scheme.{u}}
    [HasExt.{u} X.Modules] (f : X ⟶ Spec (.of k)) (F : X.Modules) (j : ℕ)
    {E : Type v} (duality : E ≃ (cohomologyOverField k f F j →ₗ[k] k))
    (h : Subsingleton E) :
    Subsingleton (Ext.{u} X.unitModule F j) :=
  subsingleton_ext_unit_of_cohomologyOverField f F j
    (subsingleton_of_dual ⟨fun x y => duality.symm.injective (h.elim (duality.symm x) (duality.symm y))⟩)

end HartshorneC
