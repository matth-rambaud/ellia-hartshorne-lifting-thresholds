module

public import HartshorneC.OddGraphWitt
public import HartshorneC.DivisorLegendreNonlift

/-! A smooth curve in a liftable product of two elliptic curves, obstructed
in the prescribed product over length-two Witt vectors. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HartshorneC.IncidenceLegendre

namespace HartshorneC.OddGraph

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- For each lift of the parameter and each lift of its Frobenius twist,
the relative Frobenius graph has no flat closed lift in the product. -/
theorem relativeFrobeniusGraph_nonlift (hp₂ : p ≠ 2) (θ θ' : W₂)
    (hθ' : red θ' = frobenius k p (red θ))
    (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
    (hH : (OddLegendre.cubic (red θ) ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    {Z : Scheme.{u}} (i : Z ⟶ product θ θ')
    [IsClosedImmersion i] [Flat (i ≫ productProjection θ θ')]
    (j : (family (red θ)).total ⟶ Z) :
    ¬ IsPullback j (relativeFrobeniusGraph p k (red θ)) i
        (productSpecialization p k θ θ' hθ') := by
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  have h₀' : red θ' ≠ 0 := by
    rw [hθ']
    exact pow_ne_zero p h₀
  have h₁' : red θ' ≠ 1 := fun h =>
    h₁ ((frobenius k p).injective ((hθ'.symm.trans h).trans (map_one _).symm))
  let : IsProper (family θ).map := (isElliptic_family_witt p k hp₂ θ h₀ h₁).1
  let : IsProper (family θ').map := (isElliptic_family_witt p k hp₂ θ' h₀' h₁').1
  exact relativeFrobeniusGraph_nonlift_of_morphism_nonlift p k θ θ' hθ'
    (DivisorLegendre.relativeFrobenius_nonlift_witt p k hp₂ θ θ' hθ' h₀ h₁ hH) i j

/-- In every odd characteristic there is a smooth proper elliptic curve
embedded in the special fibre of a smooth proper Witt surface, with no
flat embedded lift to that surface. -/
theorem exists_nonliftable_graph (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hθ : red (θ ^ p) = frobenius k p (red θ)),
      red θ ≠ 0 ∧ red θ ≠ 1 ∧
      (family (red θ)).IsElliptic ∧
      IsClosedImmersion (relativeFrobeniusGraph p k (red θ)) ∧
      IsProper (productProjection θ (θ ^ p)) ∧
      SmoothOfRelativeDimension 2 (productProjection θ (θ ^ p)) ∧
      IsPullback (productSpecialization p k θ (θ ^ p) hθ)
        (productProjection (red θ) (frobenius k p (red θ)))
        (productProjection θ (θ ^ p)) (wittReductionSpec p k) ∧
      ¬ ∃ (Z : Scheme.{u}) (i : Z ⟶ product θ (θ ^ p)) (j : (family (red θ)).total ⟶ Z),
        IsClosedImmersion i ∧ Flat (i ≫ productProjection θ (θ ^ p)) ∧
        IsPullback j (relativeFrobeniusGraph p k (red θ)) i
          (productSpecialization p k θ (θ ^ p) hθ) := by
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  obtain ⟨a, ha₀, ha₁, hH⟩ :=
    OddLegendre.exists_coeff_cubic_pow_eq_zero (k := k) p Fact.out hp₂
  obtain ⟨θ, hθ⟩ := OddLegendre.wittReduction_surjective p k a
  subst a
  have hpow : red (θ ^ p) = frobenius k p (red θ) := map_pow red θ p
  have h₁' : red (θ ^ p) ≠ 1 := fun h =>
    ha₁ ((frobenius k p).injective ((hpow.symm.trans h).trans (map_one _).symm))
  have h₀' : red (θ ^ p) ≠ 0 := by rw [map_pow]; exact pow_ne_zero p ha₀
  obtain ⟨hp, hs⟩ := isProper_smooth_product_witt p k hp₂ θ (θ ^ p) ha₀ ha₁ h₀' h₁'
  let : IsProper (family (frobenius k p (red θ))).map :=
    (isElliptic_family_frobenius p k hp₂ (red θ) ha₀ ha₁).1
  refine ⟨θ, hpow, ha₀, ha₁, isElliptic_family_field p k hp₂ _ ha₀ ha₁,
    isClosedImmersion_relativeFrobeniusGraph p k _, hp, hs,
    isPullback_productSpecialization p k θ (θ ^ p) hpow, ?_⟩
  rintro ⟨Z, i, j, hi, hf, hΓ⟩
  exact relativeFrobeniusGraph_nonlift p k hp₂ θ (θ ^ p) hpow ha₀ ha₁ hH i j hΓ

#print axioms relativeFrobeniusGraph_nonlift
#print axioms exists_nonliftable_graph

end HartshorneC.OddGraph
