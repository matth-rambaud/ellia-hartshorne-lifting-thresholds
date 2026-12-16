module

public import HartshorneC.DivisorConnectionProductDifferential
public import HartshorneC.DivisorConnectionChartReading

/-! The half-normalized target differential and its generic value on all product charts. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom HartshorneC.IncidenceLegendre
open scoped KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000

variable (p : ℕ) {k : Type u} [Field k] [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "X₀" => product param q
local notation "f₀" => productProjection param q
local notation "g₂" => pullback.snd (family param).map (family q).map
local notation "Ω₀" => relativeDifferentials f₀

variable [IsIntegral (product param (frobenius k p param))]

/-- The pullback of `dx₂/(2 y₂)` as a regular form on a product chart. -/
def productHalfTargetForm (hΔ : IsUnit (curve q).Δ) (W : (X₀).Opens) : (Ω₀).val.obj (op W) :=
  letI := chartAlgebra f₀ W
  algebraMap k Γ(X₀, W) (2⁻¹ : k) •
    restrictSection Ω₀ (le_top : W ≤ ⊤) (productTargetDifferential p param hΔ)

/-- The half-normalized differential has a single rational value, regardless
of which chart is used to read it. -/
theorem generic_productHalfTargetForm_eq (hΔ : IsUnit (curve q).Δ) (U V : (X₀).Opens)
    (hu : Nonempty U) (hv : Nonempty V) :
    genericForm f₀ U hu (productHalfTargetForm p param hΔ U) =
      genericForm f₀ V hv (productHalfTargetForm p param hΔ V) := by
  let := genericSpecAlgebra f₀
  let htop : Nonempty ↥(⊤ : (X₀).Opens) := ⟨⟨genericPoint (X₀), trivial⟩⟩
  let omega := productTargetDifferential p param hΔ
  let a := (algebraMap k (X₀).functionField) (2⁻¹ : k)
  have he (W : (X₀).Opens) (hW : Nonempty W) :
      genericForm f₀ W hW (productHalfTargetForm p param hΔ W) = a • genericForm f₀ ⊤ htop omega := by
    let := chartAlgebra f₀ W
    let i := chartGenericAlgHom f₀ W hW
    have hs : genericForm f₀ W hW (productHalfTargetForm p param hΔ W) =
        i (algebraMap k Γ(X₀, W) (2⁻¹ : k)) • genericForm f₀ W hW (restrictSection Ω₀ le_top omega) :=
      genericForm_smul f₀ W hW _ _
    rw [hs, i.commutes, genericForm_restrict f₀ le_top htop hW omega]
  rw [he U hu, he V hv]

/-- Near target infinity, the rational target form is normalized by
`du₂ = -2 v₂ ω` in the function field of the product. -/
theorem generic_productHalfTargetForm_infinity (hΔ : IsUnit (curve q).Δ) (h2 : (2 : k) ≠ 0)
    {U' : (family q).total.Opens} (hU : U' ≤ DivisorLegendre.infinityOpen q)
    (hpartial : IsUnit (restrictFunction hU (DivisorLegendre.infinityPartialZ q)))
    {W : (X₀).Opens} (hW : W ≤ g₂ ⁻¹ᵁ U') (hne : Nonempty W) :
    letI := genericSpecAlgebra f₀
    let i := chartGenericAlgHom f₀ W hne
    let u' := (g₂).appLE U' W hW (restrictFunction hU (doubleCoverU q))
    let v' := (g₂).appLE U' W hW (restrictFunction hU (doubleCoverV q))
    KaehlerDifferential.D k (X₀).functionField (i u') =
      -(2 * i v') • genericForm f₀ W hne (productHalfTargetForm p param hΔ W) := by
  let := genericSpecAlgebra f₀
  let := chartAlgebra f₀ W
  let i := chartGenericAlgHom f₀ W hne
  let u' := (g₂).appLE U' W hW (restrictFunction hU (doubleCoverU q))
  let v' := (g₂).appLE U' W hW (restrictFunction hU (doubleCoverV q))
  let omega := restrictSection Ω₀ (le_top : W ≤ ⊤) (productTargetDifferential p param hΔ)
  let d := universalRelativeDerivation f₀
  have hnorm : d.d u' = -(v' • omega) := productTargetDifferential_infinity p param hΔ hU hpartial hW
  have hd : genericForm f₀ W hne (d.d u') = KaehlerDifferential.D k (X₀).functionField (i u') :=
    genericForm_d f₀ W hne u'
  have hs (r : Γ(X₀, W)) : genericForm f₀ W hne (r • omega) = i r • genericForm f₀ W hne omega :=
    genericForm_smul f₀ W hne r omega
  change KaehlerDifferential.D k (X₀).functionField (i u') =
    -(2 * i v') • genericForm f₀ W hne (algebraMap k Γ(X₀, W) (2⁻¹ : k) • omega)
  rw [← hd, hnorm, map_neg, hs, hs, i.commutes, map_inv₀, map_ofNat, smul_smul]
  have ht : (2 : (X₀).functionField) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap k (X₀).functionField).injective.ne h2
  rw [show -(2 * i v') * (2 : (X₀).functionField)⁻¹ = -(i v') by
    rw [neg_mul, mul_comm (2 : (X₀).functionField), mul_assoc, mul_inv_cancel₀ ht, mul_one], neg_smul]

#print axioms generic_productHalfTargetForm_eq
#print axioms generic_productHalfTargetForm_infinity

end HartshorneC.DivisorConnection
