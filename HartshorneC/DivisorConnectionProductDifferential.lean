module

public import HartshorneC.DivisorConnectionGenericPoint
public import HartshorneC.IncidenceGraphChartCoordinates
public import HartshorneC.IncidenceGraphChartFinite
public import HartshorneC.DivisorLegendreDifferentialGlobal
public import HartshorneC.DivisorConnectionInfinityChart

/-! Pull back the invariant target differential to the Legendre product. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphChart
open scoped Polynomial

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

section Pullback

variable {X Y S : Scheme.{u}} (g : X ⟶ Y) (q : Y ⟶ S) (p : X ⟶ S)
  (hcomm : g ≫ q = p ≫ 𝟙 S)

/-- Pullback of a relative differential, read on a chosen subopen in the inverse image. -/
def pullbackDifferential {U : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ U)
    (alpha : (relativeDifferentials q).val.obj (op U)) : (relativeDifferentials p).val.obj (op V) :=
  restrictSection (relativeDifferentials p) h
    (((relativeDifferentialsPushforwardMap g q p (𝟙 S) hcomm).val.app (op U)).hom alpha)

/-- Pullback commutes with the universal relative derivative on chart rings. -/
theorem pullbackDifferential_d {U : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ U) (a : Γ(Y, U)) :
    pullbackDifferential g q p hcomm h ((universalRelativeDerivation q).d a) =
      (universalRelativeDerivation p).d ((g.appLE U V h).hom a) := by
  unfold pullbackDifferential
  rw [relativeDifferentialsPushforwardMap_d]
  exact ((universalRelativeDerivation p).d_map (homOfLE h).op ((g.app U).hom a)).symm

/-- Pullback of a differential is semilinear over the pullback of functions. -/
theorem pullbackDifferential_smul {U : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ U)
    (a : Γ(Y, U)) (omega : (relativeDifferentials q).val.obj (op U)) :
    pullbackDifferential g q p hcomm h (a • omega) =
      (g.appLE U V h).hom a • pullbackDifferential g q p hcomm h omega := by
  let phi := relativeDifferentialsPushforwardMap g q p (𝟙 S) hcomm
  let pull (x : (relativeDifferentials q).val.obj (op U)) :
      (relativeDifferentials p).val.obj (op (g ⁻¹ᵁ U)) := (phi.val.app (op U)).hom x
  have hsmul : pull (a • omega) = (g.app U).hom a • pull omega := (phi.val.app (op U)).hom.map_smul a omega
  change restrictSection (relativeDifferentials p) h (pull (a • omega)) = _
  rw [hsmul, restrictSection_smul]
  rfl

@[simp] theorem pullbackDifferential_neg {U : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ U)
    (omega : (relativeDifferentials q).val.obj (op U)) :
    pullbackDifferential g q p hcomm h (-omega) = -pullbackDifferential g q p hcomm h omega := by
  unfold pullbackDifferential
  rw [map_neg]
  apply ((relativeDifferentials p).presheaf.map (homOfLE h).op).hom.map_neg

/-- Restriction of a pulled-back global form can be read by first restricting
on the target and then pulling back on the source chart. -/
theorem pullbackDifferential_global_restrict {U : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ U)
    (omega : (relativeDifferentials q).val.obj (op ⊤)) :
    restrictSection (relativeDifferentials p) (le_top : V ≤ ⊤)
      (pullbackDifferential g q p hcomm (show (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤ by rw [g.preimage_top]) omega) =
      pullbackDifferential g q p hcomm h (restrictSection (relativeDifferentials q) (le_top : U ≤ ⊤) omega) := by
  let phi := relativeDifferentialsPushforwardMap g q p (𝟙 S) hcomm
  have hpre : g ⁻¹ᵁ U ≤ g ⁻¹ᵁ ⊤ := (Opens.map g.base).monotone le_top
  have hnat := PresheafOfModules.naturality_apply phi.val (homOfLE (le_top : U ≤ ⊤)).op omega
  change ((phi.val.app (op U)).hom (restrictSection (relativeDifferentials q) le_top omega)) =
    restrictSection (relativeDifferentials p) hpre ((phi.val.app (op ⊤)).hom omega) at hnat
  unfold pullbackDifferential
  rw [hnat, restrictSection_trans, restrictSection_trans]

end Pullback

section Product

variable (p : ℕ) {k : Type u} [Field k] [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "X₀" => product param q
local notation "f₀" => productProjection param q
local notation "g₂" => pullback.snd (family param).map (family q).map
local notation "f₂" => (family q).map
local notation "Ω₀" => relativeDifferentials f₀
local notation "U₂" => DivisorLegendre.affineOpen q
local notation "V" => (finiteProductOpen p param).val

/-- Commutativity for pullback through the second projection. -/
theorem productTargetDifferential_comm : g₂ ≫ f₂ = f₀ ≫ 𝟙 _ := by
  rw [Category.comp_id, productProjection_eq_snd]

/-- The pullback of `dx/y` on the second Legendre factor. -/
def productTargetDifferential (hΔ : IsUnit (curve q).Δ) : (Ω₀).val.obj (op ⊤) :=
  pullbackDifferential g₂ f₂ f₀ (productTargetDifferential_comm p param)
    (show (⊤ : (X₀).Opens) ≤ g₂ ⁻¹ᵁ ⊤ by rw [(g₂).preimage_top]) (DivisorLegendre.globalForm q hΔ)

/-- The product's finite chart lies over the second factor's finite chart. -/
theorem finiteProduct_le_second_affine : V ≤ g₂ ⁻¹ᵁ U₂ :=
  productSpecOpen_le_snd_preimage (family param).map (family q).map (affineChart param)
    (affineChart q) (affineChart_projection param) (affineChart_projection q)

/-- The second factor's invariant differential on the finite product chart
satisfies `y₂ ω = d x₂` in the actual sheaf of differentials. -/
theorem productTargetDifferential_finite (hΔ : IsUnit (curve q).Δ) :
    finiteProductRight p param (IncidenceLegendre.affineY q) •
      restrictSection Ω₀ (le_top : V ≤ ⊤) (productTargetDifferential p param hΔ) =
        (universalRelativeDerivation f₀).d (finiteProductRight p param (IncidenceLegendre.affineX q)) := by
  let h : V ≤ g₂ ⁻¹ᵁ U₂ := finiteProduct_le_second_affine p param
  let pi := pullbackDifferential g₂ f₂ f₀ (productTargetDifferential_comm p param) h
  have he := DivisorLegendre.globalForm_affine q hΔ
  change DivisorLegendre.affineY q • restrictSection (relativeDifferentials f₂)
      (le_top : U₂ ≤ ⊤) (DivisorLegendre.globalForm q hΔ) =
    (universalRelativeDerivation f₂).d (DivisorLegendre.affineX q) at he
  have he := congrArg pi he
  dsimp only [pi] at he
  rw [pullbackDifferential_smul, pullbackDifferential_d, ← pullbackDifferential_global_restrict] at he
  have hc := productSpecRingIso_inv_rightMap (family param).map (family q).map (affineChart param)
    (affineChart q) (affineChart_projection param) (affineChart_projection q)
  have hx := ConcreteCategory.congr_hom hc (IncidenceLegendre.affineX q)
  have hy := ConcreteCategory.congr_hom hc (IncidenceLegendre.affineY q)
  change finiteProductRight p param (IncidenceLegendre.affineX q) =
    ((g₂).appLE U₂ V h).hom (DivisorLegendre.affineX q) at hx
  change finiteProductRight p param (IncidenceLegendre.affineY q) =
    ((g₂).appLE U₂ V h).hom (DivisorLegendre.affineY q) at hy
  rw [hx, hy]
  exact he

#print axioms productTargetDifferential_finite

/-- Over the part of the target infinity chart where the second partial is
a unit, the pulled-back form satisfies `d u₂ = -v₂ ω`. -/
theorem productTargetDifferential_infinity (hΔ : IsUnit (curve q).Δ)
    {U' : (family q).total.Opens} (hU : U' ≤ DivisorLegendre.infinityOpen q)
    (hpartial : IsUnit (restrictFunction hU (DivisorLegendre.infinityPartialZ q)))
    {W : (X₀).Opens} (hW : W ≤ g₂ ⁻¹ᵁ U') :
    (universalRelativeDerivation f₀).d ((g₂).appLE U' W hW (restrictFunction hU (doubleCoverU q))) =
      -(((g₂).appLE U' W hW (restrictFunction hU (doubleCoverV q))) •
        restrictSection Ω₀ (le_top : W ≤ ⊤) (productTargetDifferential p param hΔ)) := by
  let omega := DivisorLegendre.globalForm q hΔ
  let hI : DivisorLegendre.infinityOpen q ≤ ⊤ := le_top
  let omegaI := DivisorLegendre.resDifferential q hI omega
  have hnorm := (DivisorLegendre.exists_global_form q hΔ).choose_spec.2.2
  change DivisorLegendre.infinityPartialZ q • omegaI =
    -(2 : Γ((family q).total, DivisorLegendre.infinityOpen q)) •
      DivisorLegendre.dSection q (DivisorLegendre.infinityX q) at hnorm
  have h := doubleCover_differential q hU omegaI hnorm hpartial
  change (universalRelativeDerivation f₂).d (restrictFunction hU (doubleCoverU q)) =
    -(restrictFunction hU (doubleCoverV q) • restrictSection (relativeDifferentials f₂) hU
      (restrictSection (relativeDifferentials f₂) hI omega)) at h
  rw [restrictSection_trans] at h
  have hp := congrArg (pullbackDifferential g₂ f₂ f₀ (productTargetDifferential_comm p param) hW) h
  rw [pullbackDifferential_d, pullbackDifferential_neg, pullbackDifferential_smul,
    ← pullbackDifferential_global_restrict] at hp
  exact hp

#print axioms productTargetDifferential_infinity

end Product

end HartshorneC.DivisorConnection
