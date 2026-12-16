module

public import HartshorneC.DivisorLegendreDifferentialCharts

/-! The coordinate change between the two Legendre opens, on their intersection. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorLegendre

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- An open-immersion chart comparison, on the rings of functions. -/
theorem chartRingIso_appLE {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (φ : A ⟶ B) (i : Spec B ⟶ X)
    (hi : Spec.map φ ≫ j = i) (h : ⊤ ≤ i ⁻¹ᵁ (j ''ᵁ ⊤)) :
    (chartRingIso j).hom ≫ i.appLE (j ''ᵁ ⊤) ⊤ h ≫ (Scheme.ΓSpecIso B).hom = φ := by
  subst i
  have hc := Scheme.Hom.appLE_comp_appLE (Spec.map φ) j (j ''ᵁ ⊤) ⊤ ⊤
    (j.preimage_image_eq ⊤).ge (by simp)
  rw [← hc, ← j.appIso_hom']
  change ((Scheme.ΓSpecIso A).inv ≫ (j.appIso ⊤).inv) ≫
    ((j.appIso ⊤).hom ≫ (Spec.map φ).appTop) ≫ (Scheme.ΓSpecIso B).hom = φ
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

variable {R : Type u} [CommRing R] (param : R)

local notation "C" => IncidenceLegendre.curve param
local notation "E" => projOf C

/-- The intersection of the two Legendre charts. -/
def overlapOpen : (E).Opens := affineOpen param ⊓ infinityOpen param

/-- The restriction of functions to a smaller open. -/
abbrev resFunction {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

local notation "A" => WeierstrassCurve.Affine.CoordinateRing
  (WeierstrassCurve.toAffine C)
local notation "B" => ChartYRing C
local notation "L" => Localization.Away (chartYZ C)

private theorem chartY_preimage_affine :
    chartY C ⁻¹ᵁ affineOpen param = PrimeSpectrum.basicOpen (chartYZ C) := by
  rw [affineOpen, Scheme.Hom.image_top_eq_opensRange, opensRange_chartZ, chartY,
    specPoint_preimage_basicOpenOf C _ _ one_pos (coordOf_mem C 2), chartYHom_coordOf_two]

/-- The affine morphism whose image is the intersection of the charts. -/
def overlapSpec : Spec (.of L) ⟶ E :=
  Spec.map (CommRingCat.ofHom (algebraMap B L)) ≫ chartY C

instance : IsOpenImmersion (overlapSpec param) := by
  unfold overlapSpec
  infer_instance

theorem overlapSpec_image : overlapSpec param ''ᵁ ⊤ = overlapOpen param := by
  unfold overlapSpec
  rw [Scheme.Hom.comp_image, Scheme.Hom.image_top_eq_opensRange]
  have hr : (Spec.map (CommRingCat.ofHom (algebraMap B L))).opensRange =
      PrimeSpectrum.basicOpen (chartYZ C) := by
    apply Opens.ext
    exact PrimeSpectrum.localization_away_comap_range L (chartYZ C)
  rw [hr, ← chartY_preimage_affine, Scheme.Hom.image_preimage_eq_opensRange_inf,
    ← Scheme.Hom.image_top_eq_opensRange, ← infinityOpen, inf_comm]
  rfl

theorem overlapSpec_top_le {U : (E).Opens} (h : overlapOpen param ≤ U) :
    ⊤ ≤ overlapSpec param ⁻¹ᵁ U := by
  have h' := (overlapSpec_image param) ▸ h
  exact ((overlapSpec param).preimage_image_eq ⊤).ge.trans
    ((Opens.map (overlapSpec param).base).map (homOfLE h')).le

/-- The comparison reading functions on the overlap in the localized
coordinate ring of the chart at infinity. -/
def readOverlap : Γ(E, overlapOpen param) ≅ CommRingCat.of L :=
  (E).presheaf.mapIso (eqToIso (overlapSpec_image param)).op ≪≫ (chartRingIso (overlapSpec param)).symm

theorem readOverlap_eq : (readOverlap param).hom =
    (overlapSpec param).appLE (overlapOpen param) ⊤ (overlapSpec_top_le param le_rfl) ≫
      (Scheme.ΓSpecIso (.of L)).hom := by
  simp only [readOverlap, chartRingIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE_assoc]

private theorem readOverlap_of_chart {S : CommRingCat.{u}} (j : Spec S ⟶ E) [IsOpenImmersion j]
    (φ : S ⟶ CommRingCat.of L) (hj : Spec.map φ ≫ j = overlapSpec param)
    (h : overlapOpen param ≤ j ''ᵁ ⊤) :
    (chartRingIso j).hom ≫ (E).presheaf.map (homOfLE h).op ≫ (readOverlap param).hom = φ := by
  rw [readOverlap_eq, Scheme.Hom.map_appLE_assoc]
  exact chartRingIso_appLE j φ (overlapSpec param) hj _

def transition : A →+* L :=
  chartZOfChartY C (algebraMap B L) (IsLocalization.Away.invSelf (S := L) (chartYZ C))
    (IsLocalization.Away.mul_invSelf (S := L) (chartYZ C))

private theorem readOverlap_of_affine :
    (chartRingIso (chartZ C)).hom ≫ (E).presheaf.map (homOfLE
      (inf_le_left : overlapOpen param ≤ affineOpen param)).op ≫
      (readOverlap param).hom = CommRingCat.ofHom (transition param) := by
  exact readOverlap_of_chart param (chartZ C) (CommRingCat.ofHom (transition param))
    (SpecMap_chartZOfChartY_chartZ C _ _ _) inf_le_left

private theorem readOverlap_of_infinity :
    (chartRingIso (chartY C)).hom ≫ (E).presheaf.map (homOfLE
      (inf_le_right : overlapOpen param ≤ infinityOpen param)).op ≫
      (readOverlap param).hom = CommRingCat.ofHom (algebraMap B L) :=
  readOverlap_of_chart param (chartY C) (CommRingCat.ofHom (algebraMap B L)) rfl inf_le_right

/-- On the overlap, the coordinate substitutions are x = Xy and Zy = 1. -/
theorem overlap_coordinate_change :
    resFunction (inf_le_left : overlapOpen param ≤ affineOpen param) (affineX param) =
      resFunction (inf_le_right : overlapOpen param ≤ infinityOpen param) (infinityX param) *
      resFunction (inf_le_left : overlapOpen param ≤ affineOpen param) (affineY param) ∧
    resFunction (inf_le_right : overlapOpen param ≤ infinityOpen param) (infinityZ param) *
      resFunction (inf_le_left : overlapOpen param ≤ affineOpen param) (affineY param) = 1 := by
  have hX : (readOverlap param).hom.hom (resFunction
      (inf_le_left : overlapOpen param ≤ affineOpen param) (affineX param)) =
      (algebraMap B L) (chartYX C) * IsLocalization.Away.invSelf (S := L) (chartYZ C) := by
    have h := congrArg (fun (t : CommRingCat.of A ⟶ CommRingCat.of L) =>
      t.hom (AdjoinRoot.of _ Polynomial.X)) (readOverlap_of_affine param)
    exact h.trans (chartZOfChartY_x C _ _ (IsLocalization.Away.mul_invSelf (S := L) (chartYZ C)))
  have hy : (readOverlap param).hom.hom (resFunction
      (inf_le_left : overlapOpen param ≤ affineOpen param) (affineY param)) =
      IsLocalization.Away.invSelf (S := L) (chartYZ C) := by
    have h := congrArg (fun (t : CommRingCat.of A ⟶ CommRingCat.of L) =>
      t.hom (AdjoinRoot.root _)) (readOverlap_of_affine param)
    exact h.trans (chartZOfChartY_y C _ _ (IsLocalization.Away.mul_invSelf (S := L) (chartYZ C)))
  have hinf (a : B) : (readOverlap param).hom.hom (resFunction
      (inf_le_right : overlapOpen param ≤ infinityOpen param)
      ((chartRingIso (chartY C)).hom.hom a)) = (algebraMap B L) a :=
    congrArg (fun (t : CommRingCat.of B ⟶ CommRingCat.of L) => t.hom a)
      (readOverlap_of_infinity param)
  have he : Function.Injective (readOverlap param).hom.hom :=
    (ConcreteCategory.isIso_iff_bijective (readOverlap param).hom).mp inferInstance |>.1
  constructor
  · apply he
    rw [map_mul, hX, hy]
    exact congrArg (· * IsLocalization.Away.invSelf (S := L) (chartYZ C)) (hinf (chartYX C)).symm
  · apply he
    rw [map_mul, map_one, hy, infinityZ, hinf]
    exact IsLocalization.Away.mul_invSelf (S := L) (chartYZ C)

#print axioms overlap_coordinate_change

end HartshorneC.DivisorLegendre
