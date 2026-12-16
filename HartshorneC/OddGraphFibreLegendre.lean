module

public import HartshorneC.OddGraphFibreCohomology
public import HartshorneC.OddGraphWitt

/-!
# The Legendre Frobenius graph as a divisor in an elliptic family

The first projection of the product with the Frobenius twist is elliptic
when pointed by the relative Frobenius graph. The product specialization
is Cartesian over the specialization of the first factor.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ModuliEllipticCurves
open HartshorneC.IncidenceLegendre Stacks.Divisors
open Stacks.FibreCohomology

namespace HartshorneC.OddGraph

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- The first projection of the Legendre product with its Frobenius twist,
pointed by the relative Frobenius graph. -/
def legendreFrobeniusGraphFamily (param : k) : PointedFamily (family param).total :=
  graphFamily (relativeFrobenius p param) (relativeFrobenius_projection p param)

theorem isElliptic_legendreFrobeniusGraphFamily (hp₂ : p ≠ 2) (param : k)
    (h₀ : param ≠ 0) (h₁ : param ≠ 1) :
    (legendreFrobeniusGraphFamily p k param).IsElliptic :=
  isElliptic_graphFamily (family (frobenius k p param))
    (isElliptic_family_frobenius p k hp₂ param h₀ h₁)
    (relativeFrobenius p param) (relativeFrobenius_projection p param)

@[simp]
theorem legendreFrobeniusGraphFamily_zero (param : k) :
    (legendreFrobeniusGraphFamily p k param).zero = relativeFrobeniusGraph p k param :=
  rfl

/-- The Frobenius graph is a relative effective Cartier divisor over the
first Legendre factor. -/
theorem isRelativeEffectiveCartierDivisor_legendreFrobeniusGraph (hp₂ : p ≠ 2) (param : k)
    (h₀ : param ≠ 0) (h₁ : param ≠ 1) :
    IsRelativeEffectiveCartierDivisor (pullback.fst (family param).map
      (family (frobenius k p param)).map) (relativeFrobeniusGraph p k param).ker := by
  let G := legendreFrobeniusGraphFamily p k param
  have hG := isElliptic_legendreFrobeniusGraphFamily p k hp₂ param h₀ h₁
  exact @PointedFamily.isRelativeEffectiveCartierDivisor_zeroDivisor _ G
    (@IsProper.toIsSeparated _ _ _ hG.1) hG.2.1

/-- On each fibre of the first projection the Frobenius graph divisor
sheaf has one-dimensional global sections and vanishing first
cohomology, and its canonical section remains nonzero. -/
theorem fibreCohomology_legendreFrobeniusGraph (hp₂ : p ≠ 2) (param : k)
    (h₀ : param ≠ 0) (h₁ : param ≠ 1) (t : (family param).total) :
    let G := legendreFrobeniusGraphFamily p k param
    let K := (family param).total.residueField t
    Module.finrank K (fibreCohomology G.map (divisorSheaf G.zeroDivisor) t 0) = 1 ∧
      Module.finrank K (fibreCohomology G.map (divisorSheaf G.zeroDivisor) t 1) = 0 ∧
      pullbackGlobalSections (G.map.fiberι t) (divisorSheaf G.zeroDivisor)
        (divisorSheafGlobalSection G.zeroDivisor) ≠ 0 :=
  fibreCohomology_zeroDivisor_and_section_ne_zero (legendreFrobeniusGraphFamily p k param)
    (isElliptic_legendreFrobeniusGraphFamily p k hp₂ param h₀ h₁) t

omit [CharP k p] in
/-- Specializing the product over the Witt ring is also the base change
of the first projection along the specialization of its first factor. -/
theorem isPullback_fst_productSpecialization (θ θ' : W₂) {param' : k}
    (hθ' : red θ' = param') :
    IsPullback (productSpecialization p k θ θ' hθ')
      (pullback.fst (family (red θ)).map (family param').map)
      (pullback.fst (family θ).map (family θ').map) (mapFamily red θ) :=
  (isPullback_productSpecialization p k θ θ' hθ').of_bot
    (productSpecialization_fst p k θ θ' hθ') (isPullback_specialization p k θ)

#print axioms isElliptic_legendreFrobeniusGraphFamily
#print axioms isRelativeEffectiveCartierDivisor_legendreFrobeniusGraph
#print axioms fibreCohomology_legendreFrobeniusGraph
#print axioms isPullback_fst_productSpecialization

end HartshorneC.OddGraph
