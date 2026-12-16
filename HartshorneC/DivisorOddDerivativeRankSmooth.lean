module

public import HartshorneC.DivisorOddDerivativeRank
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkCoordinate
public import HartshorneC.OddRamificationCut
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.RingTheory.LocalRing.CotangentQuotient

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing
open Stacks.Ample Stacks.Chow Stacks.Divisors Stacks.LocalEquationJet
open Stacks.ImmersionEvaluationSurjective Stacks.InvertibleStalk
open scoped Stacks.ModuleStalk

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem rank_locallyOfFiniteType_of_smooth {X Y : Scheme} (g : X ⟶ Y)
    [Smooth g] : LocallyOfFiniteType g := inferInstance

/-- At each closed point of a smooth curve cut out on a smooth surface, its
local equation has a nonzero first differential. -/
theorem stalkCoord_notMem_maximalIdeal_sq_of_smooth_zeroScheme
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    {L : X.Modules} [IsInvertibleModule X L] (s t : Γ(L, ⊤)) (x : X)
    (hx : IsClosed ({x} : Set X)) (ht : x ∈ nonvanishingLocus L t)
    (hs : x ∉ nonvanishingLocus L s)
    (hC : SmoothOfRelativeDimension 1 ((Stacks.Divisors.zeroScheme X L s).subschemeι ≫ f)) :
    stalkCoord L ht s ∉ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  let C := Stacks.Divisors.zeroScheme X L s
  have hxC : x ∈ C.support := by
    by_contra hn
    apply hs
    apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s x).mpr
    rwa [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  change x ∈ (C.support : Set X) at hxC
  rw [← C.range_subschemeι] at hxC
  obtain ⟨y, rfl⟩ := hxC
  let x := C.subschemeι y
  have hy : IsClosed ({y} : Set C.subscheme) := by
    have hh := hx.preimage C.subschemeι.continuous
    have hp : C.subschemeι.base ⁻¹' ({C.subschemeι y} : Set X) = {y} := by
      ext z
      change C.subschemeι z = C.subschemeι y ↔ z = y
      exact C.subschemeι.isClosedEmbedding.injective.eq_iff
    rwa [hp] at hh
  intro hsq
  let b := (L.presheaf.Γgerm x).hom t
  have hb : IsStalkBasis L x b :=
    Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L t ht
  have hker : RingHom.ker (C.subschemeι.stalkMap y).hom =
      Ideal.span {stalkCoord L ht s} := by
    rw [IdealSheafData.ker_stalkMap_subschemeι]
    exact OddSplit.stalk_zero_equation L s x hb.coord
  let A := X.presheaf.stalk x
  let B := C.subscheme.presheaf.stalk y
  let : Algebra A B := (C.subschemeι.stalkMap y).hom.toAlgebra
  let : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (C.subschemeι.stalkMap y).hom)
  have hle : RingHom.ker (algebraMap A B) ≤ maximalIdeal A ^ 2 := by
    change RingHom.ker (C.subschemeι.stalkMap y).hom ≤ _
    rw [hker, Ideal.span_singleton_le_iff_mem]
    exact hsq
  have he := finrank_cotangentSpace_eq_of_ker_le_sq
    (C.subschemeι.stalkMap_surjective y) hle
  have hA := Module.finrank_eq_card_basis (closedPointCotangentBasis f x hx)
  let : Smooth (C.subschemeι ≫ f) := SmoothOfRelativeDimension.smooth 1 _
  let : LocallyOfFiniteType (C.subschemeι ≫ f) := rank_locallyOfFiniteType_of_smooth _
  let : IsLocallyNoetherian C.subscheme := LocallyOfFiniteType.isLocallyNoetherian (C.subschemeι ≫ f)
  let : IsRegularLocalRing B := isRegularLocalRing_stalk_of_smooth_over_field (C.subschemeι ≫ f) y
  have hB := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp inferInstance
  have hd := smooth_local_dimension 1 (C.subschemeι ≫ f) y
  rw [topologicalKrullDimAt_eq_krullDimOfRing_stalk k C.subscheme (C.subschemeι ≫ f) y hy] at hd
  have hB' : Module.finrank (ResidueField B) (CotangentSpace B) = 1 := by exact_mod_cast hB.trans hd
  have hA' : Module.finrank (ResidueField A) (CotangentSpace A) = 2 := by simpa using hA
  rw [hA', hB'] at he
  omega

/-- The two cotangent coordinates of a smooth divisor at one of its closed
points are not both zero. -/
theorem sectionCotangentCoordinates_ne_zero_of_smooth_zeroScheme
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    {L : X.Modules} [IsInvertibleModule X L] (s t : Γ(L, ⊤)) (x : X)
    (hx : IsClosed ({x} : Set X)) (ht : x ∈ nonvanishingLocus L t)
    (hs : x ∉ nonvanishingLocus L s)
    (hC : SmoothOfRelativeDimension 1 ((Stacks.Divisors.zeroScheme X L s).subschemeι ≫ f)) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    sectionCotangentCoordinates f hx ht s ≠ 0 := by
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  let e := closedPointResidueEquiv f x hx
  let b := closedPointCotangentBasis f x hx
  have hn := stalkCoord_notMem_maximalIdeal_sq_of_smooth_zeroScheme f s t x hx ht hs hC
  have hm : stalkCoord L ht s ∈ maximalIdeal (X.presheaf.stalk x) :=
    (mem_maximalIdeal _).mpr (fun hu => hs ((mem_nonvanishingLocus_iff_isUnit_stalkCoord ht s).mpr hu))
  intro he
  change b.equivFun (centeredCotangent e (stalkCoord L ht s)) = 0 at he
  rw [← map_zero b.equivFun] at he
  have h := b.equivFun.injective he
  rw [centeredCotangent_apply_of_mem e ⟨_, hm⟩, Ideal.toCotangent_eq_zero] at h
  exact hn h

#print axioms sectionCotangentCoordinates_ne_zero_of_smooth_zeroScheme
#print axioms stalkCoord_notMem_maximalIdeal_sq_of_smooth_zeroScheme

end HartshorneC
