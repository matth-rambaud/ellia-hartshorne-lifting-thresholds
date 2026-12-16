module

public import HartshorneC.PinchGlueIdeal
public import HartshorneC.PinchSurfaceCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors TopologicalSpace

namespace HartshorneC

universe u

/-- Pullback of regular functions commutes with restriction of opens. -/
theorem chartApp_restrict {X T : Scheme.{u}} (v : X ⟶ T) {U V : T.Opens} (h : V ≤ U)
    (x : Γ(T, U)) :
    (v.app V).hom (chartRestrict h x) =
      chartRestrict (show v ⁻¹ᵁ V ≤ v ⁻¹ᵁ U from fun _ hx => h hx) ((v.app U).hom x) :=
  congrArg (fun φ => φ.hom x) (v.naturality (homOfLE h).op)

/-- Affine opens in the target pull back to affine opens under an affine
morphism. -/
abbrev chartPreimage {X T : Scheme.{u}} (v : X ⟶ T) [IsAffineHom v]
    (U : T.affineOpens) : X.affineOpens :=
  ⟨v ⁻¹ᵁ U.val, U.property.preimage v⟩

/-- Glue local equations given on a larger scheme to a relative Cartier
divisor over a one-point base. The overlap discrepancies are multiples
of scalars that vanish after restriction to the intermediate scheme. -/
theorem exists_relativeCartier_of_principal_charts_mod
    {A K : Type} [CommRing A] [Field K] [Subsingleton ↥(Spec (.of A))]
    (red : A →+* K) (hred : Function.Surjective red)
    {T X X₀ : Scheme} (v : X ⟶ T) [IsAffineHom v]
    {p : X ⟶ Spec (.of A)} [Flat p] [LocallyOfFinitePresentation p]
    {p₀ : X₀ ⟶ Spec (.of K)} {u₀ : X₀ ⟶ X} [IsClosedImmersion u₀]
    (hcart : IsPullback u₀ p₀ p (Spec.map (CommRingCat.ofHom red)))
    {ι : Type*} (U : ι → T.affineOpens) (hU : ∀ t : T, ∃ i, t ∈ (U i).val)
    (a : ∀ i, Γ(T, (U i).val)) (t : ∀ W : T.Opens, Γ(T, W)) (m : ℕ)
    (hkill : ∀ W : T.Opens, (v.app W).hom (t W ^ m) = 0)
    (hcompat : ∀ i j, ∃ c : Γ(T, (U i).val ⊓ (U j).val), IsUnit c ∧
      t _ ^ m ∣ c * chartRestrict inf_le_left (a i) - chartRestrict inf_le_right (a j))
    (I₀ : X₀.IdealSheafData) (hI₀ : IsEffectiveCartierDivisor I₀)
    (hI₀chart : ∀ i, I₀.ideal (chartPreimage (u₀ ≫ v) (U i)) =
        Ideal.span {(Scheme.Hom.app (u₀ ≫ v) (U i).val).hom (a i)}) :
    ∃ I : X.IdealSheafData, IsRelativeEffectiveCartierDivisor p I ∧
      I.comap u₀ = I₀ := by
  let V := fun i => chartPreimage v (U i)
  let b := fun i => (v.app (U i).val).hom (a i)
  have hV (z : X) : ∃ i, z ∈ (V i).val := hU (v z)
  have hb (i j : ι) : ∃ c : Γ(X, (V i).val ⊓ (V j).val), IsUnit c ∧
      c * chartRestrict inf_le_left (b i) = chartRestrict inf_le_right (b j) := by
    obtain ⟨c, hc, h⟩ := hcompat i j
    let W := (U i).val ⊓ (U j).val
    have hz := map_dvd (v.app W).hom h
    rw [hkill, zero_dvd_iff, map_sub, map_mul, chartApp_restrict, chartApp_restrict] at hz
    exact ⟨(v.app W).hom c, hc.map _, sub_eq_zero.mp hz⟩
  obtain ⟨I, hI⟩ := exists_idealSheaf_of_compatible_principal_charts V hV b hb
  have hl : IsLocallyPrincipal I := fun z => by
    obtain ⟨i, hi⟩ := hV z
    exact ⟨V i, hi, ⟨b i, hI i⟩⟩
  let V₀ i := chartPreimage (u₀ ≫ v) (U i)
  have heq : I.comap u₀ = I₀ := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top V₀ ?_ fun i => ?_
    · refine eq_top_iff.mpr fun z _ => ?_
      obtain ⟨i, hi⟩ := hU ((u₀ ≫ v) z)
      exact Opens.mem_iSup.mpr ⟨i, hi⟩
    · have he := Stacks.IdealSheaf.ideal_comap_of_isAffineHom I u₀ (V i)
      change (I.comap u₀).ideal (V₀ i) = _ at he
      rw [he, hI i, Ideal.map_span, Set.image_singleton, hI₀chart i]
      rfl
  refine ⟨I, isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres p I hl ?_, heq⟩
  apply cartier_on_allFibres_of_cartier_specialFibre red hred hcart I
  rwa [heq]

#print axioms exists_relativeCartier_of_principal_charts_mod

end HartshorneC
