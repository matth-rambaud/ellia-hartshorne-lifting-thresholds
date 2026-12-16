module

public import HartshorneC.DivisorConnectionBothInfinity
public import HartshorneC.DivisorConnectionFiniteInfinity
public import HartshorneC.DivisorConnectionInfinityCover
public import HartshorneC.IncidenceGraphChartIntegral
public import HartshorneC.IncidenceGraphChartDoubleCoverPower
public import HartshorneC.IncidenceGraphChartMixedCover

/-! Gluing the regular connection forms on the four Legendre product charts. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphChart HartshorneC.IncidenceGraphTwist
open HartshorneC.DivisorLegendre (affineOpen infinityOpen)
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorConnection

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] (p : ℕ) [CharP k p] [Fact p.Prime] [IsAlgClosed k]
  (hp₂ : p ≠ 2) (param : k) (h₀ : param ≠ 0) (h₁ : param ≠ 1)

local notation "q" => frobenius k p param
local notation "X₀" => product param q
local notation "f₀" => productProjection param q
local notation "U" => (finiteProductOpen p param).val
local notation "Ufi" => (finiteInfinityConnectionOpen p param).val
local notation "Uif" => (infinityFiniteConnectionOpen p param).val
local notation "Uii" => (bothInfinityConnectionOpen p param).val
local notation "L" => frobeniusGraphDifference p k hp₂ param h₀ h₁
local notation "π₁" => pullback.fst (family param).map (family q).map
local notation "π₂" => pullback.snd (family param).map (family q).map

omit [IsAlgClosed k] in
/-- The finite product chart contains a point, since it carries a nonzero coordinate function. -/
theorem finiteProductOpen_nonempty : Nonempty U := by
  let R := Γ(X₀, U)
  let : Nontrivial R := ⟨⟨finiteProductLeft p param (affineX param), 0,
    finiteProductLeft_x_ne_zero p param⟩⟩
  let Q : Spec R := Classical.choice (inferInstance : Nonempty (PrimeSpectrum R))
  exact ⟨(finiteProductOpen p param).property.isoSpec.inv Q⟩

/-- The four product chart forms glue to a connection on the Frobenius graph
minus the boundary whenever the indicated affine neighborhoods cover the product. -/
def frobeniusGraphDifferenceConnectionOfChartCover
    (hΔ : IsUnit (curve q).Δ) (h2 : (2 : k) ≠ 0)
    (hasse : (OddLegendre.cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (hcover : ∀ P : X₀, P ∈ U ∨ P ∈ Ufi ∨ P ∈ Uif ∨ P ∈ Uii) :
    ModuleConnection f₀ L := by
  let : PerfectRing k p := inferInstance
  let : IsIntegral (X₀) := isIntegral_frobeniusProduct p k hp₂ param h₀ h₁
  let hs := isElliptic_family_field p k hp₂ param h₀ h₁
  let ht := isElliptic_family_frobenius p k hp₂ param h₀ h₁
  let : SmoothOfRelativeDimension 2 f₀ := smoothOfRelativeDimension_productProjection hs ht
  let : Smooth f₀ := SmoothOfRelativeDimension.smooth 2 _
  let : IsProper (family q).map := ht.1
  let : IsSeparated (family q).map := inferInstance
  let hne := finiteProductOpen_nonempty p param
  have hb := infinityProductLeft_pow_equation p param
  refine frobeniusDifferenceConnectionOfPointwiseForms p k hp₂ param h₀ h₁
    (finiteProductRationalForm p param hΔ hne) ?_
  intro P
  rcases hcover P with h | h | h | h
  · exact finiteProduct_exists_local_connection_form p param hΔ h2 hne P h
  · obtain ⟨a, b, beta, hbeta⟩ := finiteInfinityProduct_exists_local_connection_form p param hΔ h2 hne ⟨⟨P, h⟩⟩
    exact ⟨finiteInfinityConnectionOpen p param, h, a, b, beta, hbeta⟩
  · obtain ⟨a, b, beta, hbeta⟩ := infinityFiniteProduct_exists_local_connection_form p param hΔ hp₂ hasse hne ⟨⟨P, h⟩⟩
    exact ⟨infinityFiniteConnectionOpen p param, h, a, b, beta, hbeta⟩
  · obtain ⟨a, b, beta, hbeta⟩ := bothInfinityProduct_exists_local_connection_form p param hΔ h2 hp₂ hasse hne ⟨⟨P, h⟩⟩ hb
    exact ⟨bothInfinityConnectionOpen p param, h, a, b, beta, hbeta⟩

omit [IsAlgClosed k] in
/-- The four connection neighborhoods cover the product. -/
theorem legendreConnectionChartCover (P : X₀) :
    P ∈ U ∨ P ∈ Ufi ∨ P ∈ Uif ∨ P ∈ Uii := by
  by_cases h₁ : π₁ P ∈ affineOpen param
  · by_cases h₂ : π₂ P ∈ affineOpen q
    · exact Or.inl (mem_finiteProductOpen_of_projections p param P h₁ h₂)
    · exact Or.inr (Or.inl (mem_finiteInfinityConnectionOpen_of_not_mem_finite p param P h₁ h₂))
  · by_cases h₂ : π₂ P ∈ affineOpen q
    · exact Or.inr (Or.inr (Or.inl (mem_infinityFiniteConnectionOpen_of_not_mem_finite p param P h₁ h₂)))
    · exact Or.inr (Or.inr (Or.inr (mem_bothInfinityConnectionOpen p param P h₁ h₂)))

/-- In odd characteristic the Legendre Frobenius graph minus the boundary
admits a connection when the Hasse coefficient vanishes. -/
def frobeniusGraphDifferenceConnection
    (hasse : (OddLegendre.cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0) : ModuleConnection f₀ L := by
  have h2 := isUnit_two p k hp₂
  have hq₀ : q ≠ 0 := by
    intro h
    exact h₀ ((frobenius k p).injective (h.trans (map_zero (frobenius k p)).symm))
  have hq₁ : q ≠ 1 := by
    intro h
    exact h₁ ((frobenius k p).injective (h.trans (map_one (frobenius k p)).symm))
  exact frobeniusGraphDifferenceConnectionOfChartCover p hp₂ param h₀ h₁
    (isUnit_discriminant q h2 (isUnit_iff_ne_zero.mpr hq₀) (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hq₁)))
    h2.ne_zero hasse (legendreConnectionChartCover p param)

#print axioms frobeniusGraphDifferenceConnectionOfChartCover
#print axioms frobeniusGraphDifferenceConnection

end HartshorneC.DivisorConnection
