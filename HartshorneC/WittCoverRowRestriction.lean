module

public import HartshorneC.WittCoverRows
public import HartshorneC.WittCoverLocal

/-! The row of coordinates can be read in the ambient section ring before and after
restriction to a smaller source open. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjEulerSequence

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {Y : Scheme.{u}}
  (p : Y ⟶ Spec (.of R)) {A : Y.Opens} (c : Fin 4 → Γ(Y, A))
  {a : Fin 4} (hu : IsUnit (c a))

/-- The projective morphism of a row of functions on an open subscheme. -/
def projectiveMapOfChartRow : A.toScheme ⟶ wittProjectiveSpace R :=
  projectiveMapOfCoordinateRow (A.ι ≫ p) (fun j => A.topIso.inv.hom (c j))
    (hu.map A.topIso.inv.hom)

@[reassoc] theorem projectiveMapOfChartRow_comp_structure :
    projectiveMapOfChartRow p c hu ≫ wittProjectiveStructure R = A.ι ≫ p :=
  projectiveMapOfCoordinateRow_comp_structure _ _ _

/-- After restriction to a smaller open in the abstract lift, the image of the projective
chart ratio times the restricted pivot is the restricted numerator. -/
theorem projectiveMapOfChartRow_restrict_ratio_mul {B : Y.Opens} (hBA : B ≤ A) (j l : Fin 4)
    (hB : (⊤ : B.toScheme.Opens) ≤
      (Y.homOfLE hBA ≫ projectiveMapOfChartRow p c hu) ⁻¹ᵁ wittCoordinateOpen R j) :
    chartMapOnSections (Y.homOfLE hBA ≫ projectiveMapOfChartRow p c hu)
      (wittCoordinateOpen R j) hB (chartFracSection R 3 j l) *
        (Y.presheaf.map (homOfLE hBA).op).hom (c j) =
      (Y.presheaf.map (homOfLE hBA).op).hom (c l) := by
  let g := Y.homOfLE hBA
  let f := projectiveMapOfChartRow p c hu
  let G := g.opensRange
  let D := wittCoordinateOpen R j
  have hg : (⊤ : B.toScheme.Opens) ≤ g ⁻¹ᵁ G := (g.preimage_opensRange).ge
  have hf : G ≤ f ⁻¹ᵁ D := by
    intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, g y = x := hx
    exact hB (show y ∈ (⊤ : B.toScheme.Opens) from trivial)
  let r := (g.appLE G ⊤ hg ≫ B.topIso.hom).hom
  have hr (m : Fin 4) :
      r ((A.toScheme.presheaf.map (homOfLE (le_top : G ≤ ⊤)).op).hom (A.topIso.inv.hom (c m))) =
        (Y.presheaf.map (homOfLE hBA).op).hom (c m) := by
    have hh : A.toScheme.presheaf.map (homOfLE (le_top : G ≤ ⊤)).op ≫
        g.appLE G ⊤ hg = g.appTop := by
      exact (Scheme.Hom.map_appLE g hg (homOfLE (le_top : G ≤ ⊤)).op).trans
        (Scheme.Hom.appLE_eq_app g)
    have hk : A.topIso.inv ≫ A.toScheme.presheaf.map (homOfLE (le_top : G ≤ ⊤)).op ≫
        g.appLE G ⊤ hg ≫ B.topIso.hom = Y.presheaf.map (homOfLE hBA).op := by
      rw [← Category.assoc (A.toScheme.presheaf.map _), hh, opens_topIso_naturality]
    exact ConcreteCategory.congr_hom hk (c m)
  have he (z : Γ(wittProjectiveSpace R, D)) :
      chartMapOnSections (g ≫ f) D hB z = r (f.appLE D G hf z) := by
    have hh := Scheme.Hom.appLE_comp_appLE g f D G ⊤ hf hg
    exact (ConcreteCategory.congr_hom (congrArg (· ≫ B.topIso.hom) hh) z).symm
  have hratio := projectiveMapOfCoordinateRow_ratio_mul (A.ι ≫ p)
    (fun m => A.topIso.inv.hom (c m)) (hu.map A.topIso.inv.hom) j l hf
  change f.appLE D G hf (chartFracSection R 3 j l) *
      (A.toScheme.presheaf.map (homOfLE (le_top : G ≤ ⊤)).op).hom (A.topIso.inv.hom (c j)) =
        (A.toScheme.presheaf.map (homOfLE (le_top : G ≤ ⊤)).op).hom (A.topIso.inv.hom (c l)) at hratio
  have hmul := congrArg r hratio
  rw [map_mul, hr, hr, ← he] at hmul
  exact hmul

#print axioms projectiveMapOfChartRow_restrict_ratio_mul

end HartshorneC.WittCurve
