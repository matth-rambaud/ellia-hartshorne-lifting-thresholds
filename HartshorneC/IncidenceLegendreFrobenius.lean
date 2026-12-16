module

public import HartshorneC.IncidenceLegendreWitt
public import StacksFrontier.AlgebraicGeometry.Variety.Frobenius.Twist

/-!
# Relative Frobenius of a Legendre curve

The Legendre cubic with parameter λᵖ identifies with the Frobenius twist of
the curve with parameter λ. The canonical relative Frobenius can therefore
be regarded as a morphism between the two explicit cubics.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Frobenius

namespace HartshorneC.IncidenceLegendre

universe u

theorem specMap_frobenius {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    Spec.map (CommRingCat.ofHom (frobenius R p)) =
      absoluteFrobenius (Spec (CommRingCat.of R)) p (isInCharacteristic_spec R p) := by
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of R)).inv).mp
  rw [← Scheme.ΓSpecIso_inv_naturality]
  ext a
  change (Scheme.ΓSpecIso (.of R)).inv.hom (a ^ p) =
    (absoluteFrobenius _ p (isInCharacteristic_spec R p)).appTop.hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom a)
  rw [map_pow]
  exact (absoluteFrobenius_appLE_apply _ p (isInCharacteristic_spec R p) ⊤
    (by simp) ((Scheme.ΓSpecIso (.of R)).inv.hom a)).symm

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem isPullback_absoluteFrobenius (param : k) :
    IsPullback (mapFamily (frobenius k p) param) (family (frobenius k p param)).map
      (family param).map
      (absoluteFrobenius (Spec (CommRingCat.of k)) p (isInCharacteristic_spec k p)) := by
  rw [← specMap_frobenius p]
  exact isPullback_frobenius p k param

/-- The canonical relative Frobenius, expressed on the Legendre equations. -/
def relativeFrobenius (param : k) :
    (family param).total ⟶ (family (frobenius k p param)).total :=
  (AlgebraicGeometry.relativeFrobenius _ p (isInCharacteristic_spec k p)
    (Over.mk (family param).map)).left ≫ (isPullback_absoluteFrobenius p param).isoPullback.inv

@[reassoc (attr := simp)]
theorem relativeFrobenius_projection (param : k) :
    relativeFrobenius p param ≫ (family (frobenius k p param)).map = (family param).map := by
  rw [relativeFrobenius, Category.assoc, IsPullback.isoPullback_inv_snd]
  exact AlgebraicGeometry.relativeFrobenius_snd _ p (isInCharacteristic_spec k p)
    (Over.mk (family param).map)

@[reassoc]
theorem relativeFrobenius_mapFamily (param : k) :
    relativeFrobenius p param ≫ mapFamily (frobenius k p) param =
      absoluteFrobenius (family param).total p
        (isInCharacteristic_of_hom (family param).map p (isInCharacteristic_spec k p)) := by
  rw [relativeFrobenius, Category.assoc, IsPullback.isoPullback_inv_fst]
  exact AlgebraicGeometry.relativeFrobenius_fst _ p (isInCharacteristic_spec k p)
    (Over.mk (family param).map)

theorem zero_relativeFrobenius (param : k) :
    (family param).zero ≫ relativeFrobenius p param =
      (family (frobenius k p param)).zero := by
  apply (isPullback_absoluteFrobenius p param).hom_ext
  · rw [Category.assoc, relativeFrobenius_mapFamily, zero_mapFamily, specMap_frobenius]
    exact (absoluteFrobenius_naturality (family param).zero p
      (isInCharacteristic_spec k p) _).symm
  · rw [Category.assoc, relativeFrobenius_projection,
      (family param).zero_map, (family (frobenius k p param)).zero_map]

#print axioms isPullback_absoluteFrobenius
#print axioms relativeFrobenius_projection
#print axioms relativeFrobenius_mapFamily
#print axioms zero_relativeFrobenius

end HartshorneC.IncidenceLegendre
