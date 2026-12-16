module

public import HartshorneC.IncidenceOddProjectionBoundary
public import HartshorneC.DivisorOddDerivativeFirstJets
public import StacksFrontier.RingTheory.LocalRing.MinimalGenerators

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.Bertini Stacks.ImmersionEvaluationSurjective

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- At a rational local ring, subtract the value at the closed point to obtain
a member of the maximal ideal. -/
def centeredLocalValue {k A : Type} [Field k] [CommRing A] [IsLocalRing A]
    [Algebra k A] (e : k ≃ₐ[k] ResidueField A) (a : A) : maximalIdeal A :=
  ⟨a - algebraMap k A (e.symm (residue A a)), by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    change residue A a = algebraMap k (ResidueField A) (e.symm (residue A a))
    rw [← e.commutes, Algebra.algebraMap_self, RingHom.id_apply, e.apply_symm_apply]⟩

/-- The linear map subtracting the residue. -/
def centeredLocalValueLinear {k A : Type} [Field k] [CommRing A] [IsLocalRing A]
    [Algebra k A] (e : k ≃ₐ[k] ResidueField A) : A →ₗ[k] maximalIdeal A where
  toFun := centeredLocalValue e
  map_add' a b := by
    apply Subtype.ext
    simp only [centeredLocalValue, map_add, Submodule.coe_add]
    abel
  map_smul' c a := by
    apply Subtype.ext
    change c • a - algebraMap k A (e.symm (residue A (c • a))) =
      c • (a - algebraMap k A (e.symm (residue A a)))
    simp only [Algebra.smul_def, map_mul, mul_sub]
    have hc : residue A (algebraMap k A c) = algebraMap k (ResidueField A) c := rfl
    rw [hc, e.symm.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- First differential at a rational point, expressed as a cotangent class. -/
def centeredCotangent {k A : Type} [Field k] [CommRing A] [IsLocalRing A]
    [Algebra k A] (e : k ≃ₐ[k] ResidueField A) : A →ₗ[k] CotangentSpace A :=
  ((maximalIdeal A).toCotangent.restrictScalars k).comp (centeredLocalValueLinear e)

theorem centeredCotangent_apply_of_mem {k A : Type} [Field k] [CommRing A] [IsLocalRing A]
    [Algebra k A] (e : k ≃ₐ[k] ResidueField A) (a : maximalIdeal A) :
    centeredCotangent e (a : A) = (maximalIdeal A).toCotangent a := by
  change (maximalIdeal A).toCotangent _ = _
  congr 1
  apply Subtype.ext
  change (centeredLocalValue e (a : A) : A) = (a : A)
  have ha : residue A (a : A) = 0 := by rw [residue_eq_zero_iff]; exact a.property
  simp [centeredLocalValue, ha]

/-- First-jet separation for germs vanishing at the point gives surjectivity
on cotangent classes. -/
theorem surjective_centeredCotangent_comp {k A V : Type} [Field k]
    [CommRing A] [IsLocalRing A] [Algebra k A] [AddCommGroup V] [Module k V]
    (e : k ≃ₐ[k] ResidueField A) (ψ : V →ₗ[k] A)
    (hjet : ∀ a : maximalIdeal A, ∃ v, ψ v - (a : A) ∈ maximalIdeal A ^ 2) :
    Function.Surjective ((centeredCotangent e).comp ψ) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal A) z
  obtain ⟨v, hv₂⟩ := hjet a
  have hv₁ : ψ v - (a : A) ∈ maximalIdeal A := Ideal.pow_le_self (by decide : 2 ≠ 0) hv₂
  refine ⟨v, ?_⟩
  change centeredCotangent e (ψ v) = _
  rw [← centeredCotangent_apply_of_mem e a, ← sub_eq_zero, ← map_sub,
    centeredCotangent_apply_of_mem e ⟨_, hv₁⟩, Ideal.toCotangent_eq_zero]
  exact hv₂

/-- A nonzero fixed first differential leaves one linear condition to ensure
that the next differential completes it to a basis. -/
theorem exists_rankTwo_avoidance_constraint_fixed {k K V : Type} [Field k] [Field K]
    [Algebra k K] [AddCommGroup V] [Module k V]
    (e : V →ₗ[k] (Fin 2 → K)) (he : Function.Surjective e)
    (b : Fin 2 → K) (hb : b ≠ 0) :
    ∃ ℓ : V →ₗ[k] k, ℓ ≠ 0 ∧
      ∀ v, ℓ v ≠ 0 → b 0 * e v 1 - b 1 * e v 0 ≠ 0 := by
  let d : (Fin 2 → K) →ₗ[k] K :=
    { toFun := fun t => b 0 * t 1 - b 1 * t 0
      map_add' := fun a b => by simp only [Pi.add_apply, mul_add]; abel
      map_smul' := fun a t => by
        simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply]
        ring }
  have hd : d.comp e ≠ 0 := by
    intro hz
    obtain ⟨v,hv⟩ := he (Pi.single 1 1)
    obtain ⟨w,hw⟩ := he (Pi.single 0 1)
    have h₀ := DFunLike.congr_fun hz v
    have h₁ := DFunLike.congr_fun hz w
    change b 0 * e v 1 - b 1 * e v 0 = 0 at h₀
    change b 0 * e w 1 - b 1 * e w 0 = 0 at h₁
    apply hb
    ext j
    fin_cases j
    · simpa [hv] using h₀
    · simpa [hw] using h₁
  exact exists_linearForm_of_ne_zero (d.comp e) hd

open TopologicalSpace

/-- Linear germ evaluation of chart functions over the base field. -/
def functionGermLinear {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) (x : X) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    globalSections k f X.unitModule →ₗ[k] X.presheaf.stalk x := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  exact { toFun := (X.presheaf.Γgerm x).hom
          map_add' := map_add _
          map_smul' := fun c a => by
            change (X.presheaf.Γgerm x).hom ((show Γ(X, ⊤) from baseRingHom k f c) * (show Γ(X, ⊤) from a)) =
              baseGerm f x c * (X.presheaf.Γgerm x).hom a
            rw [map_mul]
            rfl }

/-- The residue field at a closed point over an algebraically closed field is
the base field, with the germ of the structure morphism as scalar map. -/
def closedPointResidueEquiv {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed ({x} : Set X)) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    k ≃ₐ[k] ResidueField (X.presheaf.stalk x) := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  exact AlgEquiv.ofBijective (Algebra.ofId _ _) (bijective_algebraMap_residueField_of_isClosed f x hx)

/-- In an arbitrary cotangent basis of cardinality two, second-jet separation
gives every first differential. -/
theorem surjective_closedPointCotangentCoordinates {k V : Type} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : X) (hx : IsClosed ({x} : Set X))
    (b : Module.Basis (Fin 2) (ResidueField (X.presheaf.stalk x)) (CotangentSpace (X.presheaf.stalk x)))
    (ψ : V →ₗ[k] globalSections k f X.unitModule)
    (hjet : ∀ a : maximalIdeal (X.presheaf.stalk x), ∃ v,
      (X.presheaf.Γgerm x).hom (ψ v) - (a : X.presheaf.stalk x) ∈
          maximalIdeal (X.presheaf.stalk x) ^ 2) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    Function.Surjective (((b.equivFun.restrictScalars k).toLinearMap).comp
      ((centeredCotangent (closedPointResidueEquiv f x hx)).comp
        ((functionGermLinear f x).comp ψ))) := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  exact (b.equivFun.restrictScalars k).surjective.comp
    (surjective_centeredCotangent_comp (closedPointResidueEquiv f x hx)
      ((functionGermLinear f x).comp ψ) hjet)

/-- The cotangent space of a closed point of a smooth surface has a basis
with two elements. -/
def closedPointCotangentBasis {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] (x : X) (hx : IsClosed ({x} : Set X)) :
    Module.Basis (Fin 2) (ResidueField (X.presheaf.stalk x)) (CotangentSpace (X.presheaf.stalk x)) := by
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth_over_field f x
  have hr := (IsRegularLocalRing.iff_finrank_cotangentSpace (X.presheaf.stalk x)).mp inferInstance
  have hd := smooth_local_dimension 2 f x
  rw [topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f x hx] at hd
  exact Module.finBasisOfFinrankEq _ _ (by exact_mod_cast hr.trans hd)

/-- Two cotangent vectors of nonzero determinant among a family of centered
germs suffice to generate the maximal ideal. -/
theorem ideal_span_centeredLocalValue_eq_maximalIdeal_of_det {k A ι : Type}
    [Field k] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A]
    (e : k ≃ₐ[k] ResidueField A)
    (b : Module.Basis (Fin 2) (ResidueField A) (CotangentSpace A))
    (u : ι → A) (i j : ι)
    (hdet : let v := b.equivFun (centeredCotangent e (u i))
            let w := b.equivFun (centeredCotangent e (u j))
            v 0 * w 1 - v 1 * w 0 ≠ 0) :
    Ideal.span (Set.range fun z => (centeredLocalValue e (u z) : A)) = maximalIdeal A := by
  let m := maximalIdeal A
  let a := fun z => centeredLocalValue e (u z)
  let c := fun z => m.toCotangent (a z)
  have hc : Submodule.span (ResidueField A) (Set.range c) = ⊤ := by
    refine eq_top_iff.mpr fun t _ => ?_
    let v := b.equivFun (c i)
    let w := b.equivFun (c j)
    let f := b.equivFun t
    let d := v 0 * w 1 - v 1 * w 0
    have hd : d ≠ 0 := hdet
    let p := (f 0 * w 1 - f 1 * w 0) / d
    let q := (v 0 * f 1 - v 1 * f 0) / d
    have ht : t = p • c i + q • c j := by
      apply b.equivFun.injective
      rw [map_add, map_smul, map_smul]
      ext l
      change f l = p * v l + q * w l
      fin_cases l
      · change f 0 = p * v 0 + q * w 0
        dsimp only [p, q]
        field_simp [hd]
        dsimp only [d]
        ring
      · change f 1 = p * v 1 + q * w 1
        dsimp only [p, q]
        field_simp [hd]
        dsimp only [d]
        ring
    rw [ht]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  change Ideal.span (Set.range fun z => (a z : A)) = m
  have he : Submodule.span (ResidueField A) (Set.range (m.toCotangent ∘ a)) = ⊤ := hc
  rw [Set.range_comp, CotangentSpace.span_image_eq_top_iff] at he
  have hm := congrArg (Submodule.map m.subtype) he
  rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hm

open Stacks.Ample Stacks.Divisors Stacks.InvertibleStalk
open scoped Stacks.ModuleStalk

/-- At the imposed vanishing point, the complete first-jet system realizes
every cotangent class by a section that vanishes there. -/
theorem exists_stalkCoord_approx_sq_vanishing {k : Type} [Field k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f] {L : X.Modules}
    [IsInvertibleModule X L] [L.IsCoherent] (x : X)
    (hjet : Function.Surjective ((completeSectionFamily f L).evalVector x))
    (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (a : maximalIdeal (X.presheaf.stalk x)) :
    ∃ s : Γ(L, ⊤), x ∉ nonvanishingLocus L s ∧
      stalkCoord L ht s - (a : X.presheaf.stalk x) ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  let D := completeSectionFamily f L
  let b := (L.presheaf.Γgerm x).hom t
  have hb : IsStalkBasis L x b :=
    Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L t ht
  obtain ⟨v,hv⟩ := hjet (evalQuotientMk D.toBase x ((a : X.presheaf.stalk x) • b))
  have hg : ((L.presheaf.Γgerm x).hom (D.sectionOf v)) - (a : X.presheaf.stalk x) • b
      ∈ maximalSqSmul L x := (Submodule.Quotient.eq _).mp hv
  have he := (mem_maximalSqSmul_iff_coord L hb).mp hg
  rw [map_sub, hb.coord_smul] at he
  refine ⟨D.sectionOf v, ?_, he⟩
  have hl : stalkCoord L ht (D.sectionOf v) - (a : X.presheaf.stalk x) ∈
      maximalIdeal (X.presheaf.stalk x) :=
    Ideal.pow_le_self (by decide : 2 ≠ 0) he
  have hh : stalkCoord L ht (D.sectionOf v) ∈ maximalIdeal (X.presheaf.stalk x) := by
    simpa only [sub_add_cancel] using Ideal.add_mem _ hl a.property
  exact fun h => (mem_maximalIdeal _).mp hh ((mem_nonvanishingLocus_iff_isUnit_stalkCoord ht _).mp h)

/-- The coefficient of a section in a nonvanishing local frame, as a
linear map over the field of definition. -/
def stalkCoordLinear {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k))
    {L : X.Modules} [IsInvertibleModule X L] {x : X} {t : Γ(L, ⊤)}
    (ht : x ∈ nonvanishingLocus L t) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    globalSections k f L →ₗ[k] X.presheaf.stalk x := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  exact {
    toFun := stalkCoord L ht
    map_add' := stalkCoord_add ht
    map_smul' := fun c a => by
      change stalkCoord L ht ((show Γ(X, ⊤) from baseRingHom k f c) • (show Γ(L, ⊤) from a)) =
        baseGerm f x c * stalkCoord L ht a
      apply stalkCoord_eq_of_smul_Γgerm
      rw [mul_smul, stalkCoord_smul_Γgerm]
      exact (Stacks.ModuleStalk.Γgerm_smul L x (baseRingHom k f c) a).symm }

/-- Two coordinates of the differential of a section divided by a fixed
frame on a smooth surface. -/
def sectionCotangentCoordinates {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    {L : X.Modules} [IsInvertibleModule X L] {x : X} {t : Γ(L, ⊤)}
    (hx : IsClosed ({x} : Set X)) (ht : x ∈ nonvanishingLocus L t) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    globalSections k f L →ₗ[k] (Fin 2 → ResidueField (X.presheaf.stalk x)) := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  exact (((closedPointCotangentBasis f x hx).equivFun.restrictScalars k).toLinearMap).comp
    ((centeredCotangent (closedPointResidueEquiv f x hx)).comp (stalkCoordLinear f ht))

/-- The differential map is surjective once the section family realizes
every first jet whose value at the point is zero. -/
theorem surjective_sectionCotangentCoordinates_comp {k V : Type} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    {L : X.Modules} [IsInvertibleModule X L] {x : X} {t : Γ(L, ⊤)}
    (hx : IsClosed ({x} : Set X)) (ht : x ∈ nonvanishingLocus L t)
    (ψ : V →ₗ[k] globalSections k f L)
    (hjet : ∀ a : maximalIdeal (X.presheaf.stalk x), ∃ v,
      stalkCoord L ht (ψ v) - (a : X.presheaf.stalk x) ∈ maximalIdeal (X.presheaf.stalk x) ^ 2) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
    Function.Surjective ((sectionCotangentCoordinates f hx ht).comp ψ) := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  exact ((closedPointCotangentBasis f x hx).equivFun.restrictScalars k).surjective.comp
    (surjective_centeredCotangent_comp (closedPointResidueEquiv f x hx)
      ((stalkCoordLinear f ht).comp ψ) hjet)

#print axioms surjective_sectionCotangentCoordinates_comp
#print axioms exists_stalkCoord_approx_sq_vanishing
#print axioms ideal_span_centeredLocalValue_eq_maximalIdeal_of_det
#print axioms surjective_closedPointCotangentCoordinates
#print axioms exists_rankTwo_avoidance_constraint_fixed
#print axioms surjective_centeredCotangent_comp

end HartshorneC
