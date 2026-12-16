module

public import HartshorneC.OddGraphLine
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber

/-! The Legendre product is integral, so chart transition ratios can be read in its function field. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ModuliEllipticCurves
open HartshorneC.OddGraph HartshorneC.IncidenceLegendre

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false

/-- The structure map of a pointed elliptic family has geometrically integral fibres. -/
theorem geometricallyIntegral_of_isElliptic {S : Scheme.{u}} (E : PointedFamily S)
    (hE : E.IsElliptic) : GeometricallyIntegral E.map := by
  constructor
  intro K _ a Z j q hsq
  let E' := cartesianPointedFamily E hsq
  have hE' := isElliptic_of_isPullback (F := E') hsq hE
  let t : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have : IsIntegral (q.fiber t) := isIntegral_fibre_of_isElliptic E' hE' t
  have hj : IsIso (q.fiberι t) :=
    (IsPullback.of_hasPullback q _).isIso_fst_of_isIso (isIso_fromSpecResidueField_of_field K t)
  have : Nonempty Z := ⟨q.fiberι t (Classical.choice (inferInstance : Nonempty (q.fiber t)))⟩
  exact isIntegral_of_isOpenImmersion (inv (q.fiberι t))

/-- Products of two elliptic Legendre curves over the common field are integral. -/
theorem isIntegral_product_of_isElliptic {k : Type u} [Field k] (param param' : k)
    (hE : (family param).IsElliptic) (hE' : (family param').IsElliptic) :
    IsIntegral (product param param') := by
  let E := family param
  let E' := family param'
  have : GeometricallyIntegral E.map := geometricallyIntegral_of_isElliptic E hE
  have : GeometricallyIntegral E'.map := geometricallyIntegral_of_isElliptic E' hE'
  have : IsIntegral E.total := GeometricallyIntegral.isIntegral_of_subsingleton E.map
  have : IsProper E.map := hE.1
  have : IsLocallyNoetherian E.total := LocallyOfFiniteType.isLocallyNoetherian E.map
  have : SmoothOfRelativeDimension 1 E'.map := hE'.2.1
  have : Smooth E'.map := SmoothOfRelativeDimension.smooth 1 _
  exact inferInstanceAs (IsIntegral (pullback E.map E'.map))

/-- In odd characteristic the Legendre product with its Frobenius twist is integral. -/
theorem isIntegral_frobeniusProduct (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hp₂ : p ≠ 2) (param : k) (h₀ : param ≠ 0) (h₁ : param ≠ 1) :
    IsIntegral (product param (frobenius k p param)) :=
  isIntegral_product_of_isElliptic param _ (isElliptic_family_field p k hp₂ param h₀ h₁)
    (isElliptic_family_frobenius p k hp₂ param h₀ h₁)

#print axioms isIntegral_frobeniusProduct

end HartshorneC.IncidenceGraphChart
