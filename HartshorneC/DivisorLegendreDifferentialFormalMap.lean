module

public import HartshorneC.DivisorLegendreDifferentialFormal
public import HartshorneC.DivisorLegendreDifferentialOverlap
public import HartshorneC.IncidenceLegendreChart

/-! Compatibility of the formal coordinate functions with actual scheme maps. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open HartshorneC.OddLegendre

namespace HartshorneC.DivisorLegendre

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

local notation "E[" p "]" => projOf (IncidenceLegendre.curve p)
local notation "J[" p "]" => chartZ (IncidenceLegendre.curve p)
local notation "Ω[" p "]" => Scheme.Hom.relativeDifferentials (legendreMap p)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- An affine restriction of a morphism between Legendre cubics acts on
sections by the coordinate-ring map of its square with the chart immersions. -/
theorem affine_appLE_of_square {param : R} {param' : S}
    (g : E[param'] ⟶ E[param])
    (φ : IncidenceLegendre.affineRing param ⟶ IncidenceLegendre.affineRing param')
    (hg : J[param'] ≫ g = Spec.map φ ≫ J[param])
    (h : affineOpen param' ≤ g ⁻¹ᵁ affineOpen param) :
    (chartRingIso J[param]).hom ≫ g.appLE (affineOpen param) (affineOpen param') h =
      φ ≫ (chartRingIso J[param']).hom := by
  let j := J[param']
  let c := (chartRingIso j).inv
  let V := J[param] ''ᵁ ⊤
  let V' := j ''ᵁ ⊤
  let hv : V' ≤ g ⁻¹ᵁ V := h
  change (chartRingIso J[param]).hom ≫ g.appLE V V' hv = φ ≫ (chartRingIso j).hom
  apply (cancel_mono c).mp
  have hc : c = (j.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (IncidenceLegendre.affineRing param')).hom := rfl
  calc
    ((chartRingIso J[param]).hom ≫ g.appLE V V' hv) ≫ c =
        (chartRingIso J[param]).hom ≫ (j ≫ g).appLE V ⊤
          (by
            exact (j.preimage_image_eq ⊤).ge.trans
              (((Opens.map j.base).map (homOfLE hv)).le)) ≫
          (Scheme.ΓSpecIso (IncidenceLegendre.affineRing param')).hom := by
      rw [hc, Category.assoc, Scheme.Hom.appIso_hom']
      exact congrArg ((chartRingIso J[param]).hom ≫ ·)
        (Scheme.Hom.appLE_comp_appLE_assoc j g V V' ⊤ hv
          (j.preimage_image_eq ⊤).ge (Scheme.ΓSpecIso (IncidenceLegendre.affineRing param')).hom)
    _ = φ := chartRingIso_appLE J[param] φ (j ≫ g) hg.symm _
    _ = (φ ≫ (chartRingIso j).hom) ≫ c := by simp [c]

/-- Passing to the formal series chart after pulling back an affine function
uses the specified coordinate-ring map. -/
theorem formalSeriesHom_appLE {param : R} {param' a' : S}
    (c : FormalChart param' a') (g : E[param'] ⟶ E[param])
    (φ : IncidenceLegendre.affineRing param ⟶ IncidenceLegendre.affineRing param')
    (hg : J[param'] ≫ g = Spec.map φ ≫ J[param])
    (h : affineOpen param' ≤ g ⁻¹ᵁ affineOpen param) (z : Γ(E[param], affineOpen param)) :
    formalSeriesHom param' c (g.appLE (affineOpen param) (affineOpen param') h z) =
      c.toPowerSeries (φ ((chartRingIso J[param]).inv z)) := by
  let z' := (chartRingIso J[param]).inv z
  have hzz : (chartRingIso J[param]).hom z' = z := (chartRingIso J[param]).inv_hom_id_apply z
  have he := congrArg (fun (t : IncidenceLegendre.affineRing param ⟶
      Γ(E[param'], affineOpen param')) => t z') (affine_appLE_of_square g φ hg h)
  change g.appLE (affineOpen param) (affineOpen param') h ((chartRingIso J[param]).hom z') =
    (chartRingIso J[param']).hom (φ z') at he
  rw [hzz] at he
  rw [he]
  change c.toPowerSeries ((chartRingIso J[param']).inv ((chartRingIso J[param']).hom (φ z'))) = _
  rw [Iso.hom_inv_id_apply]

/-- The formal coefficient map of the structure sheaf commutes with a
change of coefficients once it does so on the affine coordinate rings. -/
theorem formalSeriesHom_map_of_square (red : R →+* S) {param a : R} {param' a' : S}
    (c : FormalChart param a) (c' : FormalChart param' a')
    (g : E[param'] ⟶ E[param])
    (φ : IncidenceLegendre.affineRing param ⟶ IncidenceLegendre.affineRing param')
    (hg : J[param'] ≫ g = Spec.map φ ≫ J[param])
    (h : affineOpen param' ≤ g ⁻¹ᵁ affineOpen param)
    (hcoeff : ∀ z : FormalChart.AffineRing param, (c.toPowerSeries z).map red =
      c'.toPowerSeries (φ z))
    (z : Γ(E[param], affineOpen param)) :
    (formalSeriesHom param c z).map red =
      formalSeriesHom param' c' (g.appLE (affineOpen param) (affineOpen param') h z) :=
  (hcoeff ((chartRingIso J[param]).inv z)).trans (formalSeriesHom_appLE c' g φ hg h z).symm

#print axioms formalSeriesHom_appLE
#print axioms formalSeriesHom_map_of_square

end HartshorneC.DivisorLegendre
