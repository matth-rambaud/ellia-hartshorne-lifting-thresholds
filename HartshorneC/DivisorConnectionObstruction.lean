module

public import HartshorneC.DivisorConnectionLegendre

/-! A line bundle with a connection and no invertible lift on one Witt product. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory
open HartshorneC.IncidenceLegendre HartshorneC.IncidenceGraphTwist HartshorneC.OddGraph
open Stacks.Ample Stacks.RelativeVeryAmple

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [IsAlgClosed k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k
local notation "X₀" θ => product (red θ) (frobenius k p (red θ))
local notation "f₀" θ => productProjection (red θ) (frobenius k p (red θ))
local notation "X₂" θ => product θ (θ ^ p)
local notation "f₂" θ => productProjection θ (θ ^ p)
local notation "Δ[" hp₂ "," θ "," h₀ "," h₁ "]" => frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁
local notation "r[" θ "," hpow "]" => productSpecialization p k θ (θ ^ p) hpow

/-- In odd characteristic one smooth proper Witt product has an invertible
module on its special fibre with a connection and no invertible lift. The
same nonlifting conclusion holds after any twist by a lifted line bundle. -/
theorem exists_frobeniusGraphDifference_connection_nonlift (hp₂ : p ≠ 2) :
    ∃ (θ : W₂) (hpow : red (θ ^ p) = frobenius k p (red θ))
      (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1),
      IsProper (f₂ θ) ∧ SmoothOfRelativeDimension 2 (f₂ θ) ∧
      IsPullback (r[θ, hpow]) (f₀ θ) (f₂ θ) (wittReductionSpec p k) ∧
      SheafOfModules.IsInvertible _ _ (Δ[hp₂, θ, h₀, h₁]) ∧
      Nonempty (ModuleConnection (f₀ θ) (Δ[hp₂, θ, h₀, h₁])) ∧
      (¬ ∃ L : (X₂ θ).Modules, SheafOfModules.IsInvertible _ _ L ∧
        Nonempty ((Scheme.Modules.pullback (r[θ, hpow])).obj L ≅ Δ[hp₂, θ, h₀, h₁])) ∧
      ∀ (H : (X₂ θ).Modules) (hInvH : SheafOfModules.IsInvertible _ _ H) (n : ℤ),
        ¬ ∃ L : (X₂ θ).Modules, SheafOfModules.IsInvertible _ _ L ∧
          Nonempty ((Scheme.Modules.pullback (r[θ, hpow])).obj L ≅
            @frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ H hInvH n) := by
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  obtain ⟨param, h₀, h₁, hasse⟩ := OddLegendre.exists_coeff_cubic_pow_eq_zero (k := k) p Fact.out hp₂
  obtain ⟨θ, hθ⟩ := OddLegendre.wittReduction_surjective p k param
  subst param
  have hpow : red (θ ^ p) = frobenius k p (red θ) := map_pow red θ p
  have h₀' : red (θ ^ p) ≠ 0 := by rw [hpow]; exact pow_ne_zero p h₀
  have h₁' : red (θ ^ p) ≠ 1 := fun h =>
    h₁ ((frobenius k p).injective ((hpow.symm.trans h).trans (map_one _).symm))
  obtain ⟨hproper, hsmooth⟩ := isProper_smooth_product_witt p k hp₂ θ (θ ^ p) h₀ h₁ h₀' h₁'
  have htwists (H : (X₂ θ).Modules) (hInvH : SheafOfModules.IsInvertible _ _ H) (n : ℤ) :
      ¬ ∃ L : (X₂ θ).Modules, SheafOfModules.IsInvertible _ _ L ∧
        Nonempty ((Scheme.Modules.pullback (r[θ, hpow])).obj L ≅
          @frobeniusGraphTwist p _ k _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ H hInvH n) := by
    rintro ⟨L, hInvL, ⟨e⟩⟩
    exact @frobeniusGraphTwist_nonlift p _ k _ _ _ hp₂ θ (θ ^ p) hpow h₀ h₁ hasse H hInvH n L hInvL e
  refine ⟨θ, hpow, h₀, h₁, hproper, hsmooth, isPullback_productSpecialization p k θ (θ ^ p) hpow,
    isInvertible_frobeniusGraphDifference p k hp₂ (red θ) h₀ h₁,
    ⟨frobeniusGraphDifferenceConnection p hp₂ (red θ) h₀ h₁ hasse⟩, ?_, htwists⟩
  rintro ⟨L, hInvL, ⟨e⟩⟩
  let L₀ := (Scheme.Modules.pullback (r[θ, hpow])).obj L
  let : IsInvertibleModule (X₂ θ) L := @isInvertibleModule_of_isInvertible _ L hInvL
  let : IsInvertibleModule (X₀ θ) L₀ := Stacks.InvertiblePullback.isInvertibleModule_pullback (r[θ, hpow]) L
  apply htwists L hInvL 0
  refine ⟨L, hInvL, ⟨e ≪≫ ?_⟩⟩
  exact (tensorModulesMapIso (X₀ θ) (Iso.refl (Δ[hp₂, θ, h₀, h₁])) (tensorPowModuleZeroIso (X₀ θ) L₀) ≪≫
    Stacks.SheafOfModules.tensorLeftFunctorObjUnitIso (X₀ θ).presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf (X₀ θ)) (Δ[hp₂, θ, h₀, h₁])).symm

#print axioms exists_frobeniusGraphDifference_connection_nonlift

end HartshorneC.DivisorConnection
