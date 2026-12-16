module

public import HartshorneC.OddFormalMapTo

/-!
# Compatibility of formal Legendre charts with coefficient maps
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HartshorneC.OddLegendre.FormalChart

open PowerSeries
open IncidenceLegendre (affineRing)

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

private theorem map_comp_chart_of_categorical_coordinates
    (f : R →+* S) {param a : R} {param₀ a₀ : S} (ha : f a = a₀)
    (s : FormalChart param a) (c : FormalChart param₀ a₀)
    (hy : (s.y : PowerSeries R).map f = (c.y : PowerSeries S))
    (ρ : affineRing param ⟶ affineRing param₀)
    (hC : ∀ r, ρ (algebraMap R (IncidenceLegendre.curve param).toAffine.CoordinateRing r) =
      algebraMap S (IncidenceLegendre.curve param₀).toAffine.CoordinateRing (f r))
    (hX : ρ (IncidenceLegendre.affineX param) = IncidenceLegendre.affineX param₀)
    (hY : ρ (IncidenceLegendre.affineY param) = IncidenceLegendre.affineY param₀) :
    (PowerSeries.map f).comp s.toPowerSeries.toRingHom =
      c.toPowerSeries.toRingHom.comp ρ.hom :=
  map_comp_chart_of_coordinates f ha s c hy ρ.hom hC hX hY

/-- The formal coordinate evaluation commutes with change of coefficients. -/
theorem affineMapTo_comp_chart (f : R →+* S) {param a : R} {param₀ a₀ : S}
    (hp : f param = param₀) (ha : f a = a₀)
    (s : FormalChart param a) (c : FormalChart param₀ a₀)
    (hy : (s.y : PowerSeries R).map f = (c.y : PowerSeries S)) :
    (PowerSeries.map f).comp s.toPowerSeries.toRingHom =
      c.toPowerSeries.toRingHom.comp (affineMapTo f param hp).hom := by
  exact map_comp_chart_of_categorical_coordinates f ha s c hy (affineMapTo f param hp)
    (affineMapTo_constants f param hp) (affineMapTo_x f param hp) (affineMapTo_y f param hp)

theorem affineMapTo_chart (f : R →+* S) {param a : R} {param₀ a₀ : S}
    (hp : f param = param₀) (ha : f a = a₀)
    (s : FormalChart param a) (c : FormalChart param₀ a₀)
    (hy : (s.y : PowerSeries R).map f = (c.y : PowerSeries S))
    (z : AffineRing param) :
    (s.toPowerSeries z).map f = c.toPowerSeries ((affineMapTo f param hp).hom z) := by
  change ((PowerSeries.map f).comp s.toPowerSeries.toRingHom) z =
    (c.toPowerSeries.toRingHom.comp (affineMapTo f param hp).hom) z
  exact congrArg (fun (g : AffineRing param →+* PowerSeries S) => g z)
    (affineMapTo_comp_chart f hp ha s c hy)

#print axioms affineMapTo_comp_chart
#print axioms affineMapTo_chart

end HartshorneC.OddLegendre.FormalChart
