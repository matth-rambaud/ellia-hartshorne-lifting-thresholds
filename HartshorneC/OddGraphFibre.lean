module

public import HartshorneC.OddGraph
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliEllipticCurvesZeroSections
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassEquationApproximation
public import StacksFrontier.AlgebraicGeometry.Picard.AbelMapDivisorLift

/-!
# The graph as a section of the first projection

The divisor of a section of a smooth family of curves is effective Cartier
after arbitrary base change. Its invertible sheaf and canonical section
identify with those of the divisor of the pulled-back section.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves
open Stacks.Divisors

namespace HartshorneC.OddGraph

universe u

/-- The first projection of a product, pointed by the graph of a morphism
over the common base. -/
def graphFamily {S X Y : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ y = x) : PointedFamily X where
  total := pullback x y
  map := pullback.fst x y
  zero := graph f hf
  zero_map := graph_fst f hf

theorem isPullback_graphFamily {S X Y : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ y = x) :
    IsPullback (pullback.snd x y) (graphFamily f hf).map y x :=
  (IsPullback.of_hasPullback x y).flip

/-- Ellipticity is preserved by base change, with any choice of section on
the pulled-back family. -/
theorem isElliptic_of_isPullback {S T : Scheme.{u}} {E : PointedFamily S} {F : PointedFamily T}
    {a : T ⟶ S} {j : F.total ⟶ E.total} (h : IsPullback j F.map E.map a)
    (hE : E.IsElliptic) : F.IsElliptic := by
  let : IsProper E.map := hE.1
  refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback h hE.1,
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback h hE.2.1, ?_⟩
  intro t
  exact (PointedFamily.isGenusOneAt_iff_of_isPullback a j h t).mpr (hE.2.2 (a t))

/-- The product projection pointed by the graph is elliptic when the
second factor is elliptic over the common base. -/
theorem isElliptic_graphFamily {S X : Scheme.{u}} {x : X ⟶ S} (E : PointedFamily S)
    (hE : E.IsElliptic) (f : X ⟶ E.total) (hf : f ≫ E.map = x) :
    (graphFamily f hf).IsElliptic :=
  isElliptic_of_isPullback (isPullback_graphFamily f hf) hE

section Cartesian

variable {S T Z : Scheme.{u}} (E : PointedFamily S) {a : T ⟶ S}
  {j : Z ⟶ E.total} {q : Z ⟶ T} (h : IsPullback j q E.map a)

/-- The base-changed section on an arbitrary presentation of the pullback. -/
def cartesianPointedFamily : PointedFamily T where
  total := Z
  map := q
  zero := (E.pullback a).zero ≫ h.isoPullback.inv
  zero_map := by
    rw [Category.assoc, h.isoPullback_inv_snd, (E.pullback a).zero_map]

@[reassoc]
theorem cartesianPointedFamily_zero_comp :
    (cartesianPointedFamily E h).zero ≫ j = a ≫ E.zero := by
  change ((E.pullback a).zero ≫ h.isoPullback.inv) ≫ j = a ≫ E.zero
  rw [Category.assoc, h.isoPullback_inv_fst]
  exact pullback.lift_fst _ _ _

theorem isPullback_cartesianPointedFamily_zero :
    IsPullback (cartesianPointedFamily E h).zero a j E.zero := by
  refine IsPullback.of_right (h₁₂ := q) (h₂₂ := E.map) ?_
    (cartesianPointedFamily_zero_comp E h) h.flip
  change IsPullback ((cartesianPointedFamily E h).zero ≫ (cartesianPointedFamily E h).map)
    a a (E.zero ≫ E.map)
  rw [(cartesianPointedFamily E h).zero_map, E.zero_map]
  exact IsPullback.id_horiz a

/-- The divisor of the pulled-back section is the inverse image of the
original divisor, in any Cartesian presentation of the base change. -/
theorem zeroDivisor_cartesianPointedFamily [IsSeparated E.map] :
    (cartesianPointedFamily E h).zeroDivisor = E.zeroDivisor.comap j := by
  let H := isPullback_cartesianPointedFamily_zero E h
  rw [PointedFamily.zeroDivisor_eq_ker, PointedFamily.zeroDivisor_eq_ker,
    ← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _

include h in
/-- The divisor of a section of a separated smooth family of curves stays
effective Cartier after arbitrary base change. -/
theorem isEffectiveCartierDivisor_zeroDivisor_comap [IsSeparated E.map]
    [SmoothOfRelativeDimension 1 E.map] : IsEffectiveCartierDivisor (E.zeroDivisor.comap j) := by
  let F := cartesianPointedFamily E h
  let : IsSeparated F.map :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h inferInstance
  let : SmoothOfRelativeDimension 1 F.map :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback h inferInstance
  rw [← zeroDivisor_cartesianPointedFamily E h]
  exact PointedFamily.isEffectiveCartierDivisor_zeroDivisor F

/-- The divisor sheaf and its canonical section commute with any Cartesian
presentation of base change. -/
theorem exists_pullback_divisorSheaf_iso [IsSeparated E.map] [SmoothOfRelativeDimension 1 E.map] :
    ∃ e : (Scheme.Modules.pullback j).obj E.zeroSheaf ≅
        divisorSheaf (cartesianPointedFamily E h).zeroDivisor,
      e.hom.app ⊤ (pullbackCanonicalSection j E.zeroDivisor) =
        divisorSheafGlobalSection (cartesianPointedFamily E h).zeroDivisor := by
  let hcartier : IsEffectiveCartierDivisor (E.zeroDivisor.comap j) :=
    isEffectiveCartierDivisor_zeroDivisor_comap E h
  let : IsPullbackDefined j E.zeroDivisor := hcartier
  let htarget : IsEffectiveCartierDivisor (cartesianPointedFamily E h).zeroDivisor := by
    rw [zeroDivisor_cartesianPointedFamily E h]
    exact isEffectiveCartierDivisor_zeroDivisor_comap E h
  obtain ⟨e, he⟩ :=
    @PointedFamily.exists_invertibleSheaf'_iso_of_eq Z _ _ hcartier htarget
      (zeroDivisor_cartesianPointedFamily E h).symm
  refine ⟨invertibleSheafPullbackIso j E.zeroDivisor ≪≫ e, ?_⟩
  change Scheme.Modules.Hom.app e.hom ⊤
    (Scheme.Modules.Hom.app (invertibleSheafPullbackIso j E.zeroDivisor).hom ⊤
      (pullbackCanonicalSection j E.zeroDivisor)) = _
  rw [invertibleSheafPullbackIso_canonicalSection]
  exact he

end Cartesian

/-- Over a field the image point of the section is closed. -/
theorem isClosed_zero_point {K : Type u} [Field K] (F : PointedFamily (Spec (.of K)))
    [IsSeparated F.map] :
    IsClosed {F.zero (IsLocalRing.closedPoint K)} := by
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  change IsClosed {F.zero z}
  simpa only [Set.image_singleton] using
    F.zero.isClosedEmbedding.isClosedMap ({z} : Set (Spec (.of K))) isClosed_singleton

/-- Over a field the zero divisor is the reduced rational point of the
section with multiplicity one. -/
theorem zeroDivisor_eq_pointDivisor {K : Type u} [Field K] (F : PointedFamily (Spec (.of K)))
    [IsSeparated F.map] :
    F.zeroDivisor = Scheme.IdealSheafData.vanishingIdeal
      (⟨{F.zero (IsLocalRing.closedPoint K)}, isClosed_zero_point F⟩ :
        Closeds F.total) ^ 1 := by
  rw [pow_one]
  exact F.zeroDivisor_eq_vanishingIdeal _

/-- In a field-valued fibre, the pulled-back divisor sheaf and section
identify with those of the degree-one point divisor. -/
theorem exists_pullback_divisorSheaf_iso_pointDivisor {S Z : Scheme.{u}} (E : PointedFamily S)
    [IsSeparated E.map] [SmoothOfRelativeDimension 1 E.map]
    {K : Type u} [Field K] {a : Spec (.of K) ⟶ S}
    {j : Z ⟶ E.total} {q : Z ⟶ Spec (.of K)} (h : IsPullback j q E.map a) :
    let F := cartesianPointedFamily E h
    let : IsSeparated F.map :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback h inferInstance
    let D := Scheme.IdealSheafData.vanishingIdeal
      (⟨{F.zero (IsLocalRing.closedPoint K)}, isClosed_zero_point F⟩ :
        Closeds F.total) ^ 1
    ∃ e : (Scheme.Modules.pullback j).obj E.zeroSheaf ≅ divisorSheaf D,
      e.hom.app ⊤ (pullbackCanonicalSection j E.zeroDivisor) = divisorSheafGlobalSection D := by
  let F := cartesianPointedFamily E h
  let : IsSeparated F.map :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h inferInstance
  dsimp only
  rw [← zeroDivisor_eq_pointDivisor F]
  exact exists_pullback_divisorSheaf_iso E h

/-- The pulled-back canonical section of the divisor of a section is
nonzero on each field-valued fibre. -/
theorem pullbackCanonicalSection_ne_zero {S Z : Scheme.{u}} (E : PointedFamily S)
    [IsSeparated E.map] [SmoothOfRelativeDimension 1 E.map]
    {K : Type u} [Field K] {a : Spec (.of K) ⟶ S}
    {j : Z ⟶ E.total} {q : Z ⟶ Spec (.of K)} (h : IsPullback j q E.map a) :
    pullbackCanonicalSection j E.zeroDivisor ≠ 0 := by
  let : Nonempty Z := ⟨(cartesianPointedFamily E h).zero (IsLocalRing.closedPoint K)⟩
  have hc := isEffectiveCartierDivisor_zeroDivisor_comap E h
  simpa only [pullbackCanonicalSection, Iso.refl_hom, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply]
    using Stacks.AbelMap.pullbackGlobalSections_ne_zero j E.zeroDivisor hc
      (divisorSheaf E.zeroDivisor) (Iso.refl _)

#print axioms isElliptic_graphFamily
#print axioms zeroDivisor_cartesianPointedFamily
#print axioms isEffectiveCartierDivisor_zeroDivisor_comap
#print axioms exists_pullback_divisorSheaf_iso
#print axioms exists_pullback_divisorSheaf_iso_pointDivisor
#print axioms pullbackCanonicalSection_ne_zero

end HartshorneC.OddGraph
