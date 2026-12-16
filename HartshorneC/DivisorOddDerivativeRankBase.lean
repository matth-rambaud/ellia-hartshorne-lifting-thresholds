module

public import HartshorneC.DivisorOddDerivativeRankUnramified
public import HartshorneC.OddPencilParameters

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Stacks.Ample Stacks.Divisors Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned
open Stacks.SectionsToProjectiveSpace Stacks.ImmersionEvaluationSurjective Stacks.InvertibleStalk

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Two chart ratios generating the maximal ideal suffice for the
projection to be unramified, regardless of the value of the third ratio. -/
theorem unramifiedAt_projectionOfSections_of_span_two_ratios {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {L : X.Modules} [IsInvertibleModule X L] (s : Fin 4 → Γ(L, ⊤))
    (hs : GeneratesStalks s) [LocallyOfFiniteType (projectionOfSections f s hs)]
    (x : X) (hx : IsClosed ({x} : Set X)) (i : Fin 4) (hi : x ∈ nvCover s i)
    (j l : {j : Fin 4 // j ≠ i})
    (hspan : Ideal.span {(X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val),
                        (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i l.val)} =
      maximalIdeal (X.presheaf.stalk x)) :
    UnramifiedAt (projectionOfSections f s hs) x := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  let e := closedPointResidueEquiv f x hx
  let r := fun z : {z : Fin 4 // z ≠ i} =>
    (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i z.val)
  let c := fun z => e.symm (residue _ (r z))
  apply unramifiedAt_projectionOfSections_of_span_centered_ratios f s hs x hx i hi c
  have hr (z : {z : Fin 4 // z ≠ i}) : r z - baseGerm f x (c z) ∈
      maximalIdeal (X.presheaf.stalk x) := (centeredLocalValue e (r z)).property
  have hz (z : {z : Fin 4 // z ≠ i}) (hm : r z ∈ maximalIdeal (X.presheaf.stalk x)) :
      r z - baseGerm f x (c z) = r z := by
    have hh : residue (X.presheaf.stalk x) (r z) = 0 := by
      rwa [residue_eq_zero_iff]
    simp [c, hh]
  change Ideal.span (Set.range fun z => r z - baseGerm f x (c z)) = _
  refine le_antisymm (Ideal.span_le.mpr (by rintro _ ⟨z,rfl⟩; exact hr z)) ?_
  have hspan' : Ideal.span {r j, r l} = maximalIdeal (X.presheaf.stalk x) := hspan
  have hj : r j ∈ maximalIdeal (X.presheaf.stalk x) :=
    hspan' ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hl : r l ∈ maximalIdeal (X.presheaf.stalk x) :=
    hspan' ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [← hspan']
  apply Ideal.span_mono
  intro z hzmem
  rcases hzmem with hzmem | hzmem
  · change z = r j at hzmem
    exact ⟨j, (hz j hj).trans hzmem.symm⟩
  · change z = r l at hzmem
    exact ⟨l, (hz l hl).trans hzmem.symm⟩

/-- The projections are unramified on a transverse base intersection at
every point where a third section is nonzero. -/
theorem unramifiedAt_projectionOfSections_of_transverse_base
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {L : X.Modules} [IsInvertibleModule X L] (s : Fin 4 → Γ(L, ⊤))
    (hs : GeneratesStalks s) [LocallyOfFiniteType (projectionOfSections f s hs)]
    (x : X) (i : Fin 4) (hi : x ∈ nvCover s i) (j l : {j : Fin 4 // j ≠ i})
    (hj : x ∈ (Stacks.Divisors.zeroScheme X L (s j.val)).support)
    (hl : x ∈ (Stacks.Divisors.zeroScheme X L (s l.val)).support)
    (hcut :
      let C := Stacks.Divisors.zeroScheme X L (s j.val)
      let D := Stacks.Divisors.zeroScheme X L (s l.val)
      SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) :
    UnramifiedAt (projectionOfSections f s hs) x := by
  let C := Stacks.Divisors.zeroScheme X L (s j.val)
  let D := Stacks.Divisors.zeroScheme X L (s l.val)
  have hx : x ∈ (C ⊔ D).support := by
    rw [Scheme.IdealSheafData.support_sup]
    exact ⟨hj, hl⟩
  obtain ⟨hred, hclosed⟩ := OddSplit.reduced_of_iterated_cut f C D hcut
  have hm : IdealSheafData.stalk (C ⊔ D) x = maximalIdeal (X.presheaf.stalk x) := by
    obtain ⟨y, hy⟩ := (show x ∈ Set.range (C ⊔ D).subschemeι by rwa [Scheme.IdealSheafData.range_subschemeι])
    rw [← hy, ← IdealSheafData.ker_stalkMap_subschemeι]
    exact ker_stalkMap_eq_maximalIdeal_of_reduced_closed_support _ hclosed _
  have hsup : IdealSheafData.stalk (C ⊔ D) x =
      IdealSheafData.stalk C x ⊔ IdealSheafData.stalk D x := by
    obtain ⟨W,hW,hw,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
    simp only [IdealSheafData.stalk_eq_map_germ _ _ ⟨W,hW⟩ hw, Scheme.IdealSheafData.ideal_sup]
    exact Ideal.map_sup _ _ _
  let b := (L.presheaf.Γgerm x).hom (s i)
  have hb : IsStalkBasis L x b :=
    Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L (s i) hi
  have hr (z : Fin 4) :
      hb.coord ((L.presheaf.Γgerm x).hom (s z)) =
        (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i z) :=
    (congrArg hb.coord (germ_ratio_smul_Γgerm s i z hi)).symm.trans (hb.coord_smul _)
  apply unramifiedAt_projectionOfSections_of_span_two_ratios f s hs x (hclosed x hx) i hi j l
  rw [← hr j.val, ← hr l.val, Ideal.span_insert,
    ← OddSplit.stalk_zero_equation L (s j.val) x hb.coord,
    ← OddSplit.stalk_zero_equation L (s l.val) x hb.coord, ← hsup]
  exact hm

#print axioms unramifiedAt_projectionOfSections_of_transverse_base

end HartshorneC
