module

public import HartshorneC.IncidenceOddProjectionDerivative
public import HartshorneC.DivisorOddDerivativeFixedSections
public import HartshorneC.DivisorOddDerivativeFamily

/-! Second jets of the coordinate functions produce reduced smooth
intersections of their relative derivative cuts. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory
open Stacks.Bertini

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- On the open where one coordinate is a smooth parameter, a linear
system separating second jets has two derivatives with smooth
zero-dimensional common zero scheme. Both choices can be kept outside
finitely many prescribed hyperplanes of the parameter space. -/
theorem exists_smooth_derivative_cuts_of_second_jets_with_condition
    {k : Type} [Field k] [IsAlgClosed k] {X S : Scheme}
    (g : X ⟶ S) [SmoothOfRelativeDimension 1 g]
    (p : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 (g ≫ p)]
    [QuasiCompact (g ≫ p)]
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ψ : V →ₗ[k] globalSections k (g ≫ p) X.unitModule)
    (h₂ : IsUnit (2 : k)) (x₀ : X) (hx₀ : IsClosed ({x₀} : Set X))
    (hjets : ∀ x : X, IsClosed ({x} : Set X) → ∀ a : X.presheaf.stalk x,
      ∃ v : V, (X.presheaf.Γgerm x).hom (ψ v) - a ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 3)
    {ι : Type*} [Finite ι]
    (ℓ : ι → V →ₗ[k] k) (hℓ : ∀ i, ℓ i ≠ 0)
    (P : V → V → Prop)
    (hP : ∀ v : V,
      SmoothOfRelativeDimension 1 (((relativeDerivativeFamily g p ψ).divisor v).subschemeι ≫ g ≫ p) →
      (∀ i, ℓ i v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → V →ₗ[k] k),
        (∀ j, m j ≠ 0) ∧ (∀ w, (∀ j, m j w ≠ 0) → P v w)) :
    ∃ (v w : V),
      let D := relativeDerivativeFamily g p ψ
      let C := D.divisor v
      let E := (D.divisor w).comap
        C.subschemeι
      SmoothOfRelativeDimension 1 (C.subschemeι ≫ g ≫ p) ∧
        SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ g ≫ p) ∧
        (∀ i, ℓ i v ≠ 0) ∧ P v w := by
  let D := relativeDerivativeFamily g p ψ
  let : IsAlgClosed D.k := inferInstanceAs (IsAlgClosed k)
  let : SmoothOfRelativeDimension 2 D.toBase :=
    inferInstanceAs (SmoothOfRelativeDimension 2 (g ≫ p))
  let : Smooth D.toBase := SmoothOfRelativeDimension.smooth 2 _
  let : LocallyOfFiniteType (g ≫ p) := inferInstanceAs (LocallyOfFiniteType D.toBase)
  let : QuasiCompact D.toBase := inferInstanceAs (QuasiCompact (g ≫ p))
  have hs (x : D.X) (hx : IsClosed ({x} : Set D.X)) : Function.Surjective (D.evalVector x) :=
    surjective_evalVector_relativeDerivativeFamily_of_second_jets g p ψ h₂ x hx (hjets x hx)
  exact exists_two_smooth_derivative_cuts_with_condition D
    (derivativeFamily_generates_of_surjective_evalVector D hs)
    (derivativeFamily_three_le_card_basisIndex_of_surj_evalVector D x₀ hx₀ (hs x₀ hx₀))
    hs ℓ hℓ P hP

/-- On the open where one coordinate is a smooth parameter, a linear
system separating second jets has two derivatives with smooth
zero-dimensional common zero scheme. Both choices can be kept outside
finitely many prescribed hyperplanes of the parameter space. -/
theorem exists_smooth_derivative_cuts_of_second_jets
    {k : Type} [Field k] [IsAlgClosed k] {X S : Scheme}
    (g : X ⟶ S) [SmoothOfRelativeDimension 1 g]
    (p : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 (g ≫ p)]
    [QuasiCompact (g ≫ p)]
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ψ : V →ₗ[k] globalSections k (g ≫ p) X.unitModule)
    (h₂ : IsUnit (2 : k)) (x₀ : X) (hx₀ : IsClosed ({x₀} : Set X))
    (hjets : ∀ x : X, IsClosed ({x} : Set X) → ∀ a : X.presheaf.stalk x,
      ∃ v : V, (X.presheaf.Γgerm x).hom (ψ v) - a ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 3)
    {ι : Type*} {κ : Type} [Finite ι] [Finite κ]
    (ℓ : ι → V →ₗ[k] k) (hℓ : ∀ i, ℓ i ≠ 0)
    (m : κ → V →ₗ[k] k) (hm : ∀ j, m j ≠ 0) :
    ∃ (v w : V),
      let D := relativeDerivativeFamily g p ψ
      let C := D.divisor v
      let E := (D.divisor w).comap
        C.subschemeι
      SmoothOfRelativeDimension 1 (C.subschemeι ≫ g ≫ p) ∧
        SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ g ≫ p) ∧
        (∀ i, ℓ i v ≠ 0) ∧ (∀ j, m j w ≠ 0) := by
  exact exists_smooth_derivative_cuts_of_second_jets_with_condition g p ψ h₂ x₀ hx₀ hjets ℓ hℓ
    (fun _ w => ∀ j, m j w ≠ 0)
    (fun _ _ _ => ⟨κ, inferInstance, m, hm, fun _ hw => hw⟩)

open Stacks.Ample Stacks.Divisors Stacks.ProjectiveFromSections Stacks.SectionsVanishingOnSubscheme
open Stacks.InvertibleStalk

/-- Ratios of sufficiently high sections constrained to vanish on a fixed
closed subscheme separate second jets on every chart where the denominator
does not vanish, outside the constrained support. -/
theorem exists_eventually_ratioSectionsLinear_second_jets
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [IsProper f] (B : X.IdealSheafData)
    (H : X.Modules) [IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      let L := tensorPowModule X H n
      ∀ (t : Γ(L, ⊤)) (U : X.Opens) (hU : U ≤ nvOpen L t)
        (y : U.toScheme), IsClosed ({U.ι y} : Set X) → U.ι y ∉ B.support →
        ∀ a : U.toScheme.presheaf.stalk y, ∃ v : vanishingSections k f B H n,
          (U.toScheme.presheaf.Γgerm y).hom (ratioSectionsLinear f t U hU v.val) - a ∈
            IsLocalRing.maximalIdeal (U.toScheme.presheaf.stalk y) ^ 3 := by
  obtain ⟨N, hN⟩ := exists_eventually_complete_second_jets_restrict_eq f B H hH
  refine ⟨N, ?_⟩
  intro n hn L t U hU y hy hyB a
  let x := U.ι y
  have ht : x ∈ nonvanishingLocus L t := hU y.property
  let : IsIso (U.ι.stalkMap y) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 y
  have hsurj : Function.Surjective (U.ι.stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso (U.ι.stalkMap y) |>.surjective
  obtain ⟨a₀, ha₀⟩ := hsurj a
  obtain ⟨s, hs, hjet⟩ := hN n hn x hy hyB t ht 0 a₀
  have hs₀ : pullbackGlobalSections B.subschemeι L s = 0 := hs.trans (map_zero _)
  refine ⟨⟨s, hs₀⟩, ?_⟩
  have hb := Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L t ht
  have he : hb.coord ((L.presheaf.Γgerm x).hom s) = stalkCoord L ht s :=
    stalkCoord_eq_of_smul_Γgerm ht (hb.smul_coord _)
  have he' := germ_ratioSectionsLinear_eq_coord f t s U hU y hb
  change (U.toScheme.presheaf.Γgerm y).hom (ratioSectionsLinear f t U hU s) - a ∈ _
  rw [he', he, ← ha₀, ← map_sub, ← IsLocalRing.map_maximalIdeal_of_surjective _ hsurj,
    ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hjet

#print axioms exists_eventually_ratioSectionsLinear_second_jets
#print axioms exists_smooth_derivative_cuts_of_second_jets
#print axioms exists_smooth_derivative_cuts_of_second_jets_with_condition

end HartshorneC
