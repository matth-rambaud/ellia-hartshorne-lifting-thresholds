module

public import HartshorneC.IncidenceAbelSectionLift
public import HartshorneC.IncidenceLegendreProduct

/-! The two standard affine charts cover the Legendre product over an affine open of its first factor. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.IncidenceAbel

universe u

set_option backward.isDefEq.respectTransparency false

/-- Over an affine open of the first factor, the inverse images of the two Weierstrass charts
of the second factor cover the product by affines. -/
theorem exists_twoAffineCover_legendreProduct {R : Type u} [CommRing R]
    (param param' : R) (U : (IncidenceLegendre.family param).total.affineOpens) :
    ∃ V : Stacks.TwoAffineCech.Cover.{u} →
        ((pullback.fst (IncidenceLegendre.family param).map
          (IncidenceLegendre.family param').map) ⁻¹ᵁ U.val).toScheme.Opens,
      ⊤ = ⨆ i, V i ∧ ∀ i, IsAffineOpen (V i) := by
  let E := IncidenceLegendre.family param
  let E' := IncidenceLegendre.family param'
  let W := IncidenceLegendre.curve param'
  let f := pullback.fst E.map E'.map
  let p := (f ⁻¹ᵁ U.val).ι ≫ pullback.snd E.map E'.map
  have hsq : IsPullback p (f ∣_ U.val) E'.map (U.val.ι ≫ E.map) :=
    (isPullback_morphismRestrict f U.val).flip.paste_horiz (IsPullback.of_hasPullback E.map E'.map).flip
  have : IsAffine U.val.toScheme := U.property
  have : IsAffineHom (U.val.ι ≫ E.map) := isAffineHom_of_isAffine _
  have : IsAffineHom p := MorphismProperty.of_isPullback hsq.flip ‹_›
  let C (i : Stacks.TwoAffineCech.Cover.{u}) : E'.total.Opens :=
    Fin.cases (chartZ W).opensRange (fun _ => (chartY W).opensRange) i.down
  have hC : (⊤ : E'.total.Opens) = ⨆ i, C i := by
    refine le_antisymm ?_ le_top
    have hZ := le_iSup C (⟨0⟩ : Stacks.TwoAffineCech.Cover.{u})
    have hY := le_iSup C (⟨1⟩ : Stacks.TwoAffineCech.Cover.{u})
    change (chartZ W).opensRange ≤ _ at hZ
    change (chartY W).opensRange ≤ _ at hY
    have hZY : (chartZ W).opensRange ⊔ (chartY W).opensRange = ⊤ := by
      rw [opensRange_chartZ, opensRange_chartY, basicOpenOf_two_sup_basicOpenOf_one]
    exact hZY ▸ sup_le hZ hY
  have hCaff (i : Stacks.TwoAffineCech.Cover.{u}) : IsAffineOpen (C i) := by
    obtain ⟨i⟩ := i
    fin_cases i
    · exact isAffineOpen_opensRange (chartZ W)
    · exact isAffineOpen_opensRange (chartY W)
  refine ⟨fun i => p ⁻¹ᵁ C i, ?_, fun i => (hCaff i).preimage p⟩
  rw [← Scheme.Hom.preimage_iSup, ← hC, Scheme.Hom.preimage_top]

#print axioms exists_twoAffineCover_legendreProduct

end HartshorneC.IncidenceAbel
