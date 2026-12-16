module

public import HartshorneC.DivisorConnectionInfinityChart
public import Mathlib.AlgebraicGeometry.ResidueField

/-! Residue values at points outside the finite Legendre chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.DivisorLegendre
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorConnection

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] (param : k)

local notation "C" => curve param
local notation "E" => projOf C
local notation "U∞" => infinityOpen param
local notation "τ" => infinityX param
local notation "σ" => infinityZ param
local notation "Λ" => constantSection param (infinityOpen param) param

/-- The projective infinity coordinate is nonzero exactly where the finite chart overlaps. -/
theorem infinityZ_basicOpen : (E).basicOpen σ = affineOpen param ⊓ U∞ := by
  have hpre : chartY C ⁻¹ᵁ affineOpen param = PrimeSpectrum.basicOpen (chartYZ C) := by
    rw [affineOpen, Scheme.Hom.image_top_eq_opensRange, opensRange_chartZ, chartY,
      specPoint_preimage_basicOpenOf C _ _ one_pos (coordOf_mem C 2), chartYHom_coordOf_two]
  rw [show σ = ((chartY C).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (chartYZ C)) from rfl,
    ← Scheme.image_basicOpen, basicOpen_eq_of_affine, ← hpre,
    Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.image_top_eq_opensRange, inf_comm]
  rfl

/-- Outside the finite chart, the two reciprocal coordinates vanish in the
residue field and the second partial evaluates to one. -/
theorem infinity_evaluation (P : E) (hi : P ∈ U∞) (hf : P ∉ affineOpen param) :
    let ev := (E).evaluation U∞ P hi
    ev (doubleCoverU param) = 0 ∧ ev (doubleCoverV param) = 0 ∧ ev (infinityPartialZ param) = 1 := by
  let ev := ((E).evaluation U∞ P hi).hom
  have hσ : ev σ = 0 := by
    apply ((E).evaluation_eq_zero_iff_notMem_basicOpen P hi σ).mpr
    rw [infinityZ_basicOpen]
    exact fun h => hf h.1
  have heq : σ = τ ^ 3 - (1 + Λ) * τ ^ 2 * σ + Λ * τ * σ ^ 2 := by
    apply sub_eq_zero.mp
    exact infinity_equation param
  have hτ : ev τ = 0 := by
    have hh := congrArg ev heq
    simp only [map_add, map_sub, map_mul, map_one, map_pow, hσ, mul_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, add_zero] at hh
    exact eq_zero_of_pow_eq_zero hh.symm
  change ev (doubleCoverU param) = 0 ∧ ev (doubleCoverV param) = 0 ∧ ev (infinityPartialZ param) = 1
  simp [doubleCoverU, doubleCoverV, infinityPartialZ, map_sub, map_add, map_mul, map_pow, hτ, hσ]

/-- Pullback of a section along a scheme map, followed by evaluation at a
point, is obtained by mapping the corresponding residue field value. -/
theorem appLE_evaluation {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (x : X) (hx : x ∈ V) (r : Γ(Y, U)) :
    X.evaluation V x hx (f.appLE U V h r) =
      f.residueFieldMap x (Y.evaluation U (f x) (h hx) r) := by
  rw [Scheme.evaluation_naturality_apply f x (h hx) r]
  change X.residue x (X.presheaf.germ V x hx ((X.presheaf.map (homOfLE h).op) (f.app U r))) =
    X.residue x (X.presheaf.germ (f ⁻¹ᵁ U) x (h hx) (f.app U r))
  rw [X.presheaf.germ_res_apply]

#print axioms infinity_evaluation
#print axioms appLE_evaluation

end HartshorneC.DivisorConnection
