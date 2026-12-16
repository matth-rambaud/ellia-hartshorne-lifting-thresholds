module

public import HartshorneC.OddFormalReduction
public import HartshorneC.OddFormalSchemeLift

/-!
# Change of coefficients in formal Legendre coordinates
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HartshorneC.OddLegendre.FormalChart

open PowerSeries
open IncidenceLegendre (affineRing affineMap)

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

@[simp] theorem affineMapTo_refl (f : R →+* S) (param : R) :
    affineMapTo f param rfl = affineMap f param := by
  simp [affineMapTo]

@[simp] theorem affineMapTo_x (f : R →+* S) (param : R) {param₀ : S} (h : f param = param₀) :
    affineMapTo f param h (IncidenceLegendre.affineX param) = IncidenceLegendre.affineX param₀ := by
  cases h
  exact (congrArg (fun (t : affineRing param ⟶ affineRing (f param)) =>
    t (IncidenceLegendre.affineX param)) (affineMapTo_refl f param)).trans
      (IncidenceLegendre.affineMap_x f param)

@[simp] theorem affineMapTo_y (f : R →+* S) (param : R) {param₀ : S} (h : f param = param₀) :
    affineMapTo f param h (IncidenceLegendre.affineY param) = IncidenceLegendre.affineY param₀ := by
  cases h
  exact (congrArg (fun (t : affineRing param ⟶ affineRing (f param)) =>
    t (IncidenceLegendre.affineY param)) (affineMapTo_refl f param)).trans
      (IncidenceLegendre.affineMap_y f param)

@[simp] theorem affineMapTo_constants (f : R →+* S) (param : R) {param₀ : S}
    (h : f param = param₀) (r : R) :
    affineMapTo f param h (algebraMap R (IncidenceLegendre.curve param).toAffine.CoordinateRing r) =
      algebraMap S (IncidenceLegendre.curve param₀).toAffine.CoordinateRing (f r) := by
  cases h
  exact (congrArg (fun (t : affineRing param ⟶ affineRing (f param)) =>
    t (algebraMap R (IncidenceLegendre.curve param).toAffine.CoordinateRing r))
    (affineMapTo_refl f param)).trans (IncidenceLegendre.affineMap_constants f param r)

#print axioms affineMapTo_x
#print axioms affineMapTo_y
#print axioms affineMapTo_constants

end HartshorneC.OddLegendre.FormalChart
