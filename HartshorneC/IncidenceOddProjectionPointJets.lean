module

public import HartshorneC.IncidenceOddProjectionSelection
public import HartshorneC.DivisorOddBertiniJets

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory TopologicalSpace IsLocalRing
open Stacks.Bertini Stacks.ProjectiveFromSections Stacks.Ample Stacks.InvertibleStalk
open Stacks.SectionsVanishingOnSubscheme

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The subspace of the complete system whose sections vanish at one point. -/
abbrev pointVanishingProjectionFamily {k : Type} [Field k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [IsInvertibleModule X L] [L.IsCoherent] (x : X) : FamilyDivisors.{0, 0} where
  k := k
  X := X
  toBase := f
  L := L
  V := sectionVanishingSubmodule (completeSectionFamily f L) x
  ψ := (sectionVanishingSubmodule (completeSectionFamily f L) x).subtype
  basis := Module.finBasis k (sectionVanishingSubmodule (completeSectionFamily f L) x)

/-- Every section of the point-vanishing system vanishes at its designated point. -/
theorem pointVanishingProjectionFamily_vanishes {k : Type} [Field k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [IsInvertibleModule X L] [L.IsCoherent] (x : X)
    (v : (pointVanishingProjectionFamily f L x).V) :
    x ∉ nonvanishingLocus L ((pointVanishingProjectionFamily f L x).sectionOf v) :=
  (mem_sectionVanishingSubmodule (completeSectionFamily f L) x v.val).mp v.property

/-- Second-jet separation away from the chosen base point passes to chart
functions of the point-vanishing system. -/
theorem pointVanishingProjectionFamily_ratio_second_jets
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [IsInvertibleModule X L] [L.IsCoherent]
    (x₀ : X)
    (hjets : ∀ (x : X), IsClosed ({x} : Set X) → x₀ ≠ x →
      ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (w : X.presheaf.stalk x),
        ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
          stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3)
    (t : Γ(L, ⊤)) (U : X.Opens) (hU : U ≤ nvOpen L t) (hx₀U : x₀ ∉ U) :
    ∀ y : U.toScheme, IsClosed ({y} : Set U.toScheme) →
      ∀ a : U.toScheme.presheaf.stalk y, ∃ v : (pointVanishingProjectionFamily f L x₀).V,
        (U.toScheme.presheaf.Γgerm y).hom
          (ratioSectionsLinear f t U hU ((pointVanishingProjectionFamily f L x₀).sectionOf v)) - a ∈
            maximalIdeal (U.toScheme.presheaf.stalk y) ^ 3 := by
  intro y hy a
  let x := U.ι y
  have hc : IsClosed ({x} : Set X) := by
    let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
    apply isClosed_singleton_of_isLocallyClosed_singleton
    rw [show ({x} : Set X) = U.ι.base '' ({y} : Set U.toScheme) by simp [x]]
    exact hy.isLocallyClosed.image U.ι.isOpenEmbedding.isInducing
      U.ι.isOpenEmbedding.isOpen_range.isLocallyClosed
  have hne : x₀ ≠ x := fun e => hx₀U (e ▸ y.property)
  have ht : x ∈ nonvanishingLocus L t := hU y.property
  let : IsIso (U.ι.stalkMap y) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 y
  have hsurj : Function.Surjective (U.ι.stalkMap y).hom :=
    (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap y)).surjective
  obtain ⟨a₀, ha₀⟩ := hsurj a
  obtain ⟨s, hs, hjet⟩ := hjets x hc hne t ht a₀
  refine ⟨⟨s, (mem_sectionVanishingSubmodule (completeSectionFamily f L) x₀ s).mpr hs⟩, ?_⟩
  have hb := Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L t ht
  have he : hb.coord ((L.presheaf.Γgerm x).hom s) = stalkCoord L ht s :=
    stalkCoord_eq_of_smul_Γgerm ht (hb.smul_coord _)
  have he' := germ_ratioSectionsLinear_eq_coord f t s U hU y hb
  change (U.toScheme.presheaf.Γgerm y).hom (ratioSectionsLinear f t U hU s) - a ∈ _
  rw [he', he, ← ha₀, ← map_sub, ← IsLocalRing.map_maximalIdeal_of_surjective _ hsurj,
    ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hjet

/-- The point-vanishing sections generate away from that point if
they separate second jets there in the frames of the complete system. -/
theorem pointVanishingProjectionFamily_generates_off_point
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [IsInvertibleModule X L] [L.IsCoherent]
    (x₀ : X) (hx₀ : IsClosed ({x₀} : Set X))
    (hframes : ∀ (x : X), IsClosed ({x} : Set X) → ∃ t : Γ(L, ⊤), x ∈ nonvanishingLocus L t)
    (hjets : ∀ (x : X), IsClosed ({x} : Set X) → x₀ ≠ x →
      ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (w : X.presheaf.stalk x),
        ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
          stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3) :
    ∀ x : X, x ≠ x₀ → ∃ v : (pointVanishingProjectionFamily f L x₀).V,
      x ∈ nonvanishingLocus L ((pointVanishingProjectionFamily f L x₀).sectionOf v) := by
  let D := pointVanishingProjectionFamily f L x₀
  let V : Set X := ⋃ v : D.V, nonvanishingLocus L (D.sectionOf v)
  have hopen : IsOpen V := isOpen_iUnion fun v =>
    Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X L (D.sectionOf v)
  have hV (x : X) (hx : IsClosed ({x} : Set X)) (hne : x ≠ x₀) : x ∈ V := by
    obtain ⟨t, ht⟩ := hframes x hx
    obtain ⟨s, hs, hjet⟩ := hjets x hx hne.symm t ht 1
    have hu : IsUnit (stalkCoord L ht s) := by
      by_contra hn
      have ha := (mem_maximalIdeal _).mpr hn
      have hb := Ideal.pow_le_self (by decide : 3 ≠ 0) hjet
      have hc := (maximalIdeal (X.presheaf.stalk x)).sub_mem ha hb
      rw [sub_sub_cancel] at hc
      exact Ideal.one_notMem _ hc
    let v : D.V := ⟨s, (mem_sectionVanishingSubmodule (completeSectionFamily f L) x₀ s).mpr hs⟩
    exact Set.mem_iUnion.mpr ⟨v, (mem_nonvanishingLocus_iff_isUnit_stalkCoord ht s).mpr hu⟩
  intro x hne
  apply Set.mem_iUnion.mp
  by_contra hxf
  let A : Set X := Vᶜ ∩ ({x₀} : Set X)ᶜ
  have hA : A.Nonempty := ⟨x, hxf, hne⟩
  have hloc : IsLocallyClosed A := hopen.isClosed_compl.isLocallyClosed.inter
    hx₀.isOpen_compl.isLocallyClosed
  have hJ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨z, ⟨hz, hzne⟩, hzc⟩ := jacobsonSpace_iff_locallyClosed.mp hJ A hA hloc
  exact hz (hV z hzc hzne)

/-- The ratios for a fixed chart, as a linear map on sections vanishing
at the chosen point. -/
def pointVanishingProjectionChartFunctions
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [IsInvertibleModule X L] [L.IsCoherent]
    (x₀ : X) (t : Γ(L, ⊤)) (U : X.Opens) (hU : U ≤ nvOpen L t) :
    (pointVanishingProjectionFamily f L x₀).V →ₗ[k] globalSections k (U.ι ≫ f) U.toScheme.unitModule :=
  (ratioSectionsLinear f t U hU).comp (pointVanishingProjectionFamily f L x₀).ψ

#print axioms pointVanishingProjectionFamily_generates_off_point
#print axioms pointVanishingProjectionFamily_vanishes
#print axioms pointVanishingProjectionFamily_ratio_second_jets

end HartshorneC
