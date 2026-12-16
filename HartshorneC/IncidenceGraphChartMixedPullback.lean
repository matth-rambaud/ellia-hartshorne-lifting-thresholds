module

public import HartshorneC.IncidenceGraphChartCoordinates
public import HartshorneC.IncidenceLegendreAffineFrobenius
public import HartshorneC.IncidenceGraphChartInfinityMap
public import HartshorneC.DivisorConnectionInfinityChart

/-! Restrictions of the graph and its projection maps to Legendre chart overlaps. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HartshorneC.IncidenceLegendre
open HartshorneC.DivisorLegendre (affineOpen infinityOpen overlapOpen resFunction chartRingIso)
open Stacks.Frobenius

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Restrict

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

theorem appLE_congr_hom {g : X ⟶ Y} (h : f = g) {U : Y.Opens} {V : X.Opens}
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

theorem appLE_app_of_comp (g : Y ⟶ Z) (t : X ⟶ Z) (ht : f ≫ g = t)
    {U : Z.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U)
    (ht' : f ⁻¹ᵁ V ≤ t ⁻¹ᵁ U) :
    g.appLE U V h ≫ f.app V = t.appLE U (f ⁻¹ᵁ V) ht' := by
  rw [f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr_hom _ ht _ _

theorem appLE_resFunction_source {U : Y.Opens} {V V' : X.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (h' : V' ≤ V) (a : Γ(Y, U)) :
    resFunction h' (f.appLE U V h a) = f.appLE U V' (h'.trans h) a := by
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map f h (homOfLE h').op) a

theorem appLE_resFunction_target {U U' : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U')
    (h' : U' ≤ U) (hV : V ≤ f ⁻¹ᵁ U) (a : Γ(Y, U)) :
    f.appLE U' V h (resFunction h' a) = f.appLE U V hV a := by
  exact ConcreteCategory.congr_hom (Scheme.Hom.map_appLE f h (homOfLE h').op) a

end Restrict

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (param : k)

local notation "q" => frobenius k p param
local notation "F" => relativeFrobenius p param

/-- Relative Frobenius preserves the finite chart condition. -/
theorem relativeFrobenius_preimage_affineOpen : F ⁻¹ᵁ affineOpen q = affineOpen param := by
  change F ⁻¹ᵁ (affineChart q ''ᵁ ⊤) = affineChart param ''ᵁ ⊤
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.image_top_eq_opensRange,
    ← mapFamily_preimage_affineChart (frobenius k p) param, ← Scheme.Hom.comp_preimage,
    relativeFrobenius_mapFamily, absoluteFrobenius_preimage]

/-- Relative Frobenius preserves the infinity chart condition. -/
theorem relativeFrobenius_preimage_infinityOpen : F ⁻¹ᵁ infinityOpen q = infinityOpen param := by
  change F ⁻¹ᵁ (infinityChart q ''ᵁ ⊤) = infinityChart param ''ᵁ ⊤
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.image_top_eq_opensRange,
    ← mapFamily_preimage_infinityChart (frobenius k p) param, ← Scheme.Hom.comp_preimage,
    relativeFrobenius_mapFamily, absoluteFrobenius_preimage]

/-- Pulling the target finite coordinate back to the source raises it to the p-th power. -/
theorem relativeFrobenius_appLE_affineX
    {V : (family param).total.Opens} (h : V ≤ affineOpen param)
    (hF : V ≤ F ⁻¹ᵁ affineOpen q) :
    (F).appLE (affineOpen q) V hF (DivisorLegendre.affineX q) =
      resFunction h (DivisorLegendre.affineX param) ^ p := by
  let h0 : affineOpen param ≤ F ⁻¹ᵁ affineOpen q :=
    (relativeFrobenius_preimage_affineOpen p param).ge
  have hh : (F).appLE (affineOpen q) (affineOpen param) h0 (DivisorLegendre.affineX q) =
      DivisorLegendre.affineX param ^ p := by
    have H := ConcreteCategory.congr_hom (chartRingIso_appLE (affineChart q) (affineChart param)
      F (affineFrobenius p param) (affineChart_relativeFrobenius p param) h0) (affineX q)
    refine H.trans ?_
    change (chartRingIso (affineChart param)).hom (affineFrobenius p param (affineX q)) = _
    rw [affineFrobenius_x, map_pow]
    rfl
  calc
    _ = resFunction h ((F).appLE (affineOpen q) (affineOpen param) h0 (DivisorLegendre.affineX q)) :=
      (appLE_resFunction_source F h0 h (DivisorLegendre.affineX q)).symm
    _ = _ := by rw [hh, map_pow]

#print axioms relativeFrobenius_preimage_affineOpen
#print axioms relativeFrobenius_preimage_infinityOpen
#print axioms relativeFrobenius_appLE_affineX

end HartshorneC.IncidenceGraphChart
