module

public import HartshorneC.DivisorConnectionInfinityFinite
public import HartshorneC.DivisorConnectionInfinityPoints
public import HartshorneC.DivisorConnectionMixedChartOpens

/-! The connection basic opens contain the points of the two mixed Legendre charts
where the infinity factor lies outside its finite chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HartshorneC.IncidenceLegendre
open HartshorneC.DivisorLegendre (affineOpen infinityOpen infinityPartialZ affineOpen_sup_infinityOpen)
open HartshorneC.DivisorConnection
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass (chartY chartY_projectionOf)

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000

variable {X : Scheme.{u}} {U : X.Opens}

/-- If one factor is a nonunit in the stalk, subtracting its product from one is a unit. -/
theorem mem_basicOpen_one_sub_mul_of_not_mem (P : X) (hP : P ∈ U) (x u : Γ(X, U))
    (hu : P ∉ X.basicOpen u) : P ∈ X.basicOpen (1 - x * u) := by
  rw [X.mem_basicOpen _ P hP] at hu ⊢
  let g := X.presheaf.germ U P hP
  change IsUnit (g (1 - x * u))
  rw [map_sub, map_one, map_mul]
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  exact fun h => hu (isUnit_of_mul_isUnit_right h)

/-- Changing the sign of a section does not alter its basic open. -/
theorem mem_basicOpen_neg (P : X) (hP : P ∈ U) (x : Γ(X, U))
    (hx : P ∈ X.basicOpen x) : P ∈ X.basicOpen (-x) := by
  rw [X.mem_basicOpen _ P hP] at hx ⊢
  rw [map_neg]
  exact hx.neg

variable {k : Type u} [Field k] (p : ℕ) [CharP k p] [Fact p.Prime] (param : k)

local notation "q" => frobenius k p param
local notation "S" => product param q
local notation "π₁" => pullback.fst (family param).map (family q).map
local notation "π₂" => pullback.snd (family param).map (family q).map
local notation "Ufi" => (finiteInfinityProductOpen p param).val
local notation "Uif" => (infinityFiniteProductOpen p param).val

/-- A point outside the finite chart belongs to the projective infinity chart. -/
theorem mem_infinityOpen_of_not_mem_affine (a : k) (t : (family a).total)
    (ht : t ∉ affineOpen a) : t ∈ infinityOpen a := by
  have H : t ∈ affineOpen a ⊔ infinityOpen a := by rw [affineOpen_sup_infinityOpen]; trivial
  exact (Opens.mem_sup.mp H).resolve_left ht

/-- The two factor projections detect membership in the finite product chart. -/
theorem mem_finiteProductOpen_of_projections (P : S)
    (hx : (π₁) P ∈ affineOpen param) (hz : (π₂) P ∈ affineOpen q) :
    P ∈ (finiteProductOpen p param).val := by
  change P ∈ (productSpecOpen (family param).map (family q).map (affineChart param)
    (affineChart q) (affineChart_projection param) (affineChart_projection q)).val
  rw [productSpecOpen_eq_inf, ← Scheme.Hom.image_top_eq_opensRange,
    ← Scheme.Hom.image_top_eq_opensRange]
  exact ⟨hx, hz⟩

/-- Membership of the mixed finite-infinity chart is tested on its two projections. -/
theorem mem_finiteInfinityProductOpen (P : S)
    (hx : (π₁) P ∈ affineOpen param) (hu : (π₂) P ∈ infinityOpen q) :
    P ∈ Ufi := by
  change P ∈ (productSpecOpen (family param).map (family q).map (affineChart param)
    (chartY (curve q)) (affineChart_projection param) (chartY_projectionOf (curve q))).val
  rw [productSpecOpen_eq_inf, ← Scheme.Hom.image_top_eq_opensRange,
    ← Scheme.Hom.image_top_eq_opensRange]
  exact ⟨hx, hu⟩

/-- Membership of the mixed infinity-finite chart is tested on its two projections. -/
theorem mem_infinityFiniteProductOpen (P : S)
    (hu : (π₁) P ∈ infinityOpen param) (hx : (π₂) P ∈ affineOpen q) :
    P ∈ Uif := by
  change P ∈ (productSpecOpen (family param).map (family q).map (chartY (curve param))
    (affineChart q) (chartY_projectionOf (curve param)) (affineChart_projection q)).val
  rw [productSpecOpen_eq_inf, ← Scheme.Hom.image_top_eq_opensRange,
    ← Scheme.Hom.image_top_eq_opensRange]
  exact ⟨hu, hx⟩

/-- The finite-infinity neighborhood contains a product point when the target reciprocal
coordinate vanishes and the target infinity partial is a unit there. -/
theorem mem_finiteInfinityConnectionOpen_of_projection (P : S)
    (hx : (π₁) P ∈ affineOpen param) (hu : (π₂) P ∈ infinityOpen q)
    (hu₀ : (π₂) P ∉ (family q).total.basicOpen (doubleCoverU q))
    (hpartial : (π₂) P ∈ (family q).total.basicOpen (infinityPartialZ q)) :
    P ∈ (finiteInfinityConnectionOpen p param).val := by
  let r := targetInfinityPullRight param q (affineChart param) (affineChart_projection param)
  have hP : P ∈ Ufi := mem_finiteInfinityProductOpen p param P hx hu
  have hU : Ufi ≤ π₂ ⁻¹ᵁ infinityOpen q :=
    productSpecOpen_le_snd_preimage _ _ _ _ (affineChart_projection param) (chartY_projectionOf (curve q))
  have htest (s : Γ((family q).total, infinityOpen q)) :
      (S).basicOpen (r s) = Ufi ⊓ π₂ ⁻¹ᵁ ((family q).total.basicOpen s) :=
    Scheme.basicOpen_appLE (π₂) Ufi (infinityOpen q) hU s
  have hu₀' : P ∉ (S).basicOpen (finiteInfinityRightU p param) := by
    change P ∉ (S).basicOpen (r (doubleCoverU q))
    rw [htest]
    exact fun m => hu₀ (Opens.mem_inf.mp m).2
  change P ∈ (S).basicOpen (finiteInfinityConnectionTest p param)
  rw [finiteInfinityConnectionTest, Scheme.basicOpen_mul]
  refine ⟨mem_basicOpen_one_sub_mul_of_not_mem P hP _ _ hu₀', ?_⟩
  rw [htest]
  exact ⟨hP, hpartial⟩

/-- The infinity-finite neighborhood contains a product point when the source reciprocal
coordinate vanishes there. -/
theorem mem_infinityFiniteConnectionOpen_of_projection (P : S)
    (hu : (π₁) P ∈ infinityOpen param) (hx : (π₂) P ∈ affineOpen q)
    (hu₀ : (π₁) P ∉ (family param).total.basicOpen (doubleCoverU param)) :
    P ∈ (infinityFiniteConnectionOpen p param).val := by
  have hP : P ∈ Uif := mem_infinityFiniteProductOpen p param P hu hx
  have hU : Uif ≤ π₁ ⁻¹ᵁ infinityOpen param :=
    productSpecOpen_le_fst_preimage _ _ _ _ (chartY_projectionOf (curve param)) (affineChart_projection q)
  have hu₀' : P ∉ (S).basicOpen (infinityFiniteLeftU p param ^ p) := by
    rw [Scheme.basicOpen_pow (S) (infinityFiniteLeftU p param) (Fact.out : p.Prime).pos]
    change P ∉ (S).basicOpen ((π₁).appLE (infinityOpen param) Uif hU (doubleCoverU param))
    rw [Scheme.basicOpen_appLE]
    exact fun m => hu₀ (Opens.mem_inf.mp m).2
  have h := mem_basicOpen_one_sub_mul_of_not_mem P hP (infinityFiniteRightX p param)
    (infinityFiniteLeftU p param ^ p) hu₀'
  have H := mem_basicOpen_neg P hP _ h
  change P ∈ (S).basicOpen (infinityFiniteRightX p param * infinityFiniteLeftU p param ^ p - 1)
  simpa only [neg_sub] using H

/-- A finite source point paired with a target point outside the finite chart belongs to
the finite-infinity connection neighborhood. -/
theorem mem_finiteInfinityConnectionOpen_of_not_mem_finite (P : S)
    (hx : (π₁) P ∈ affineOpen param) (hnot : (π₂) P ∉ affineOpen q) :
    P ∈ (finiteInfinityConnectionOpen p param).val := by
  have hi := mem_infinityOpen_of_not_mem_affine q ((π₂) P) hnot
  obtain ⟨hu, _, hpartial⟩ := infinity_evaluation q ((π₂) P) hi hnot
  refine mem_finiteInfinityConnectionOpen_of_projection p param P hx hi ?_ ?_
  · exact ((family q).total.evaluation_eq_zero_iff_notMem_basicOpen
      ((π₂) P) hi (doubleCoverU q)).mp hu
  · apply ((family q).total.evaluation_ne_zero_iff_mem_basicOpen
      ((π₂) P) hi (infinityPartialZ q)).mp
    exact fun hz => one_ne_zero (hpartial.symm.trans hz)

/-- A source point outside the finite chart paired with a finite target point belongs to
the infinity-finite connection neighborhood. -/
theorem mem_infinityFiniteConnectionOpen_of_not_mem_finite (P : S)
    (hnot : (π₁) P ∉ affineOpen param) (hx : (π₂) P ∈ affineOpen q) :
    P ∈ (infinityFiniteConnectionOpen p param).val := by
  have hi := mem_infinityOpen_of_not_mem_affine param ((π₁) P) hnot
  obtain ⟨hu, _, _⟩ := infinity_evaluation param ((π₁) P) hi hnot
  exact mem_infinityFiniteConnectionOpen_of_projection p param P hi hx
    (((family param).total.evaluation_eq_zero_iff_notMem_basicOpen
      ((π₁) P) hi (doubleCoverU param)).mp hu)

#print axioms mem_finiteInfinityConnectionOpen_of_not_mem_finite
#print axioms mem_infinityFiniteConnectionOpen_of_not_mem_finite

end HartshorneC.IncidenceGraphChart
