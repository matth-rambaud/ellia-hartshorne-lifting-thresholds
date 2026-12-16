module

public import HartshorneC.IncidenceGraphTwistBoundary
public import HartshorneC.IncidenceGraphTwistCancel
public import HartshorneC.OddGraphLineLift

/-! Simultaneous nonliftability of the Frobenius graph minus the boundary with liftable twists. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph
open Stacks.Ample
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence

namespace HartshorneC.IncidenceGraphTwist

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

theorem isInvertible_frobeniusBoundaryLine (hp₂ : p ≠ 2) (param : k)
    (h₀ : param ≠ 0) (h₁ : param ≠ 1) :
    AlgebraicGeometry.SheafOfModules.IsInvertible _ _ (boundaryLine param (frobenius k p param)) := by
  have hE := isElliptic_family_frobenius p k hp₂ param h₀ h₁
  have : IsProper (family (frobenius k p param)).map := hE.1
  have : SmoothOfRelativeDimension 1 (family (frobenius k p param)).map := hE.2.1
  exact isInvertible_boundaryLine _ _

/-- The line bundle `𝒪(Γ − B)` on the special surface, where `B` is the first factor
times the zero section of the second factor. -/
abbrev frobeniusGraphDifference (hp₂ : p ≠ 2) (param : k) (h₀ : param ≠ 0) (h₁ : param ≠ 1) :
    (product param (frobenius k p param)).Modules :=
  let hB := isInvertible_frobeniusBoundaryLine p k hp₂ param h₀ h₁
  letI := @isInvertibleModule_of_isInvertible _ (boundaryLine param (frobenius k p param)) hB
  twistModule _ (boundaryLine param (frobenius k p param))
    (legendreFrobeniusGraphLineBundle p k param) (-1)

theorem isInvertible_frobeniusGraphDifference (hp₂ : p ≠ 2) (param : k)
    (h₀ : param ≠ 0) (h₁ : param ≠ 1) :
    AlgebraicGeometry.SheafOfModules.IsInvertible _ _ (frobeniusGraphDifference p k hp₂ param h₀ h₁) := by
  let hB := isInvertible_frobeniusBoundaryLine p k hp₂ param h₀ h₁
  have hB' := @isInvertibleModule_of_isInvertible _ (boundaryLine param (frobenius k p param)) hB
  exact @isInvertible_twistModule _ _ _ hB'
    (isInvertible_legendreFrobeniusGraphLineBundle p k hp₂ param h₀ h₁) (-1)

/-- For an invertible module `H` on the Witt surface, the special-surface line bundle
`𝒪(Γ − B) ⊗ (H|₀)^{⊗ n}`. -/
abbrev frobeniusGraphTwist (hp₂ : p ≠ 2) (θ θ' : W₂)
    (hθ' : red θ' = frobenius k p (red θ)) (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
    (H : (product θ θ').Modules) [hInvH : AlgebraicGeometry.SheafOfModules.IsInvertible (product θ θ').sheaf.obj
      (product θ θ').ringCatSheaf.property H] (n : ℤ) :
    (product (red θ) (frobenius k p (red θ))).Modules :=
  let r := productSpecialization p k θ θ' hθ'
  letI := @isInvertibleModule_of_isInvertible _ H hInvH
  letI := Stacks.InvertiblePullback.isInvertibleModule_pullback r H
  twistModule _ ((Scheme.Modules.pullback r).obj H)
    (frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁) n

theorem isInvertible_frobeniusGraphTwist (hp₂ : p ≠ 2) (θ θ' : W₂)
    (hθ' : red θ' = frobenius k p (red θ)) (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
    (H : (product θ θ').Modules) [hInvH : AlgebraicGeometry.SheafOfModules.IsInvertible (product θ θ').sheaf.obj
      (product θ θ').ringCatSheaf.property H] (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible _ _ (frobeniusGraphTwist p k hp₂ θ θ' hθ' h₀ h₁ H n) := by
  let hH := @isInvertibleModule_of_isInvertible _ H hInvH
  have hH₀ := Stacks.InvertiblePullback.isInvertibleModule_pullback (productSpecialization p k θ θ' hθ') H
  exact @isInvertible_twistModule _ _ _ hH₀
    (isInvertible_frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁) n

/-- For a Legendre curve with vanishing Hasse coefficient, the entire family of liftable
twists of `𝒪(Γ − B)` fails to lift on the fixed Witt product. -/
theorem frobeniusGraphTwist_nonlift [IsAlgClosed k] (hp₂ : p ≠ 2) (θ θ' : W₂)
    (hθ' : red θ' = frobenius k p (red θ)) (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
    (hH : (OddLegendre.cubic (red θ) ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (H : (product θ θ').Modules) [hInvH : AlgebraicGeometry.SheafOfModules.IsInvertible (product θ θ').sheaf.obj
      (product θ θ').ringCatSheaf.property H] (n : ℤ)
    (L : (product θ θ').Modules) [hInvL : AlgebraicGeometry.SheafOfModules.IsInvertible (product θ θ').sheaf.obj
      (product θ θ').ringCatSheaf.property L]
    (e : (Scheme.Modules.pullback (productSpecialization p k θ θ' hθ')).obj L ≅
      frobeniusGraphTwist p k hp₂ θ θ' hθ' h₀ h₁ H n) : False := by
  let r := productSpecialization p k θ θ' hθ'
  let Δ := frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁
  let hH' := @isInvertibleModule_of_isInvertible _ H hInvH
  have hH₀ := Stacks.InvertiblePullback.isInvertibleModule_pullback r H
  obtain ⟨M, hM, ⟨eM⟩⟩ := @exists_invertibleLift_of_twist _ _ r Δ H hH'
    ((Scheme.Modules.pullback r).obj H) hH₀ (Iso.refl _) n L hInvL e
  have h₀' : red θ' ≠ 0 := by rw [hθ']; exact pow_ne_zero p h₀
  have h₁' : red θ' ≠ 1 := fun h =>
    h₁ ((frobenius k p).injective ((hθ'.symm.trans h).trans (map_one _).symm))
  have hE := isElliptic_family_witt p k hp₂ θ' h₀' h₁'
  have : IsProper (family θ').map := hE.1
  have : SmoothOfRelativeDimension 1 (family θ').map := hE.2.1
  let B := boundaryLine θ θ'
  let B₀ := boundaryLine (red θ) (frobenius k p (red θ))
  have hB := @isInvertibleModule_of_isInvertible _ B (isInvertible_boundaryLine θ θ')
  have hB₀ := @isInvertibleModule_of_isInvertible _ B₀
    (isInvertible_frobeniusBoundaryLine p k hp₂ (red θ) h₀ h₁)
  obtain ⟨N, hN, ⟨eN⟩⟩ := @exists_invertibleLift_of_twist _ _ r
    (legendreFrobeniusGraphLineBundle p k (red θ)) B hB B₀ hB₀
    (boundaryLinePullbackIso p k θ θ' hθ') (-1) M hM eM
  exact @legendreFrobeniusGraphLineBundle_nonlift p _ k _ _ _ hp₂ θ θ' hθ' h₀ h₁ hH N hN eN

/-- For every odd prime, one fixed smooth proper Witt product supports the simultaneous
nonliftability statement for all choices of the twisting line bundle and all integer exponents. -/
theorem exists_simultaneous_nonliftable_frobeniusGraphTwists [IsAlgClosed k] (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hθ' : red (θ ^ p) = frobenius k p (red θ))
      (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1),
      IsProper (productProjection θ (θ ^ p)) ∧
      SmoothOfRelativeDimension 2 (productProjection θ (θ ^ p)) ∧
      IsPullback (productSpecialization p k θ (θ ^ p) hθ')
        (productProjection (red θ) (frobenius k p (red θ)))
        (productProjection θ (θ ^ p)) (wittReductionSpec p k) ∧
      ∀ (H : (product θ (θ ^ p)).Modules)
        (hInvH : AlgebraicGeometry.SheafOfModules.IsInvertible _ _ H) (n : ℤ),
        ¬ ∃ L : (product θ (θ ^ p)).Modules,
          AlgebraicGeometry.SheafOfModules.IsInvertible _ _ L ∧
          Nonempty ((Scheme.Modules.pullback (productSpecialization p k θ (θ ^ p) hθ')).obj L ≅
            @frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hθ' h₀ h₁ H hInvH n) := by
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  obtain ⟨param, h₀, h₁, hH⟩ := OddLegendre.exists_coeff_cubic_pow_eq_zero (k := k) p Fact.out hp₂
  obtain ⟨θ, hθ⟩ := OddLegendre.wittReduction_surjective p k param
  subst param
  have hθ' : red (θ ^ p) = frobenius k p (red θ) := map_pow red θ p
  have h₀' : red (θ ^ p) ≠ 0 := by rw [hθ']; exact pow_ne_zero p h₀
  have h₁' : red (θ ^ p) ≠ 1 := fun h =>
    h₁ ((frobenius k p).injective ((hθ'.symm.trans h).trans (map_one _).symm))
  obtain ⟨hp, hs⟩ := isProper_smooth_product_witt p k hp₂ θ (θ ^ p) h₀ h₁ h₀' h₁'
  refine ⟨θ, hθ', h₀, h₁, hp, hs, isPullback_productSpecialization p k θ (θ ^ p) hθ', ?_⟩
  rintro H hInvH n ⟨L, hInvL, ⟨e⟩⟩
  exact @frobeniusGraphTwist_nonlift p _ k _ _ _ hp₂ θ (θ ^ p) hθ' h₀ h₁ hH H hInvH n L hInvL e

#print axioms isInvertible_frobeniusGraphTwist
#print axioms frobeniusGraphTwist_nonlift
#print axioms exists_simultaneous_nonliftable_frobeniusGraphTwists

end HartshorneC.IncidenceGraphTwist
