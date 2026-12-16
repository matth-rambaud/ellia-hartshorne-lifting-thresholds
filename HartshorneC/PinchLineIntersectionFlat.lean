module

public import HartshorneC.PinchLineSplit
public import HartshorneC.PinchSurfaceCartier
public import HartshorneC.DivisorFibreBase
public import StacksFrontier.RingTheory.Flat.Nilpotent

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors Stacks.BaseAdicFiltration

namespace HartshorneC

/-- A flat scheme with one reduced rational special-fibre point over a
principal truncation is isomorphic to the coefficient spectrum. -/
theorem isIso_of_flat_rational_specialFibre
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {Z : Scheme} (p : Z ⟶ Spec (.of (Trunc π n))) [Flat p]
    (u : Spec (.of K) ⟶ Z)
    (h : IsPullback u (𝟙 (Spec (.of K))) p (Spec.map (CommRingCat.ofHom (truncRed ρ hr hn)))) :
    IsIso p := by
  let A := Trunc π n
  let red := truncRed ρ hr hn
  let t := truncMap π n π
  let I : Ideal A := Ideal.span {t}
  have hs : Function.Surjective red := truncRed_surjective hρ hr hn
  have hk : RingHom.ker red = I := truncRed_ker hρ hπ hr hn
  have ht : t ^ n = 0 := by
    change (truncMap π n π) ^ n = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hinil : IsNilpotent I := ⟨n, by
    change (Ideal.span {t} : Ideal A) ^ n = ⊥
    rw [Ideal.span_singleton_pow, ht, Ideal.span_singleton_zero]⟩
  have hnil : RingHom.ker red ≤ nilradical A := by
    rw [hk, show I = Ideal.span {t} from rfl, Ideal.span_singleton_le_iff_mem, mem_nilradical]
    exact ⟨n, ht⟩
  have hu := isHomeomorph_of_nilpotent_coefficient_change red hs hnil h
  have : Subsingleton ↥Z := hu.surjective.subsingleton
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (u (IsLocalRing.closedPoint K))
  have htop : U.val = ⊤ := Opens.ext (Set.eq_univ_of_forall fun x => by
    rw [Subsingleton.elim x (u (IsLocalRing.closedPoint K))]
    exact hU)
  have hZ : IsAffineOpen (⊤ : Z.Opens) := htop ▸ U.property
  let V : Z.affineOpens := ⟨⊤, hZ⟩
  let B := Γ(Z, (⊤ : Z.Opens))
  let := sectionsAlgebra p (⊤ : Z.Opens)
  have hB : Module.Flat A B := flat_sections_of_flat p V
  let q := (u.app ⊤).hom
  have hredclosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom red)) :=
    IsClosedImmersion.spec_of_surjective _ hs
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip hredclosed
  have hqs : Function.Surjective q := u.app_surjective ⊤ hZ
  have hqk : RingHom.ker q = I.map (algebraMap A B) := by
    change RingHom.ker (u.app ⊤).hom = _
    rw [affine_fibre_kernel red t hs hk h ⊤ hZ, Ideal.map_span, Set.image_singleton]
    rfl
  let r := fibreScalar (𝟙 (Spec (.of K))) (u ⁻¹ᵁ (⊤ : Z.Opens))
  have hrs : Function.Bijective r := by
    have hb (W : (Spec (.of K)).Opens) (hW : W = ⊤) :
        Function.Bijective (fibreScalar (𝟙 (Spec (.of K))) W) := by
      subst W
      unfold fibreScalar
      have hid : (𝟙 (Spec (.of K)) : Spec (.of K) ⟶ Spec (.of K)).appLE ⊤ ⊤ le_top = 𝟙 _ := rfl
      rw [hid]
      exact (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.bijective
    exact hb _ (by simp)
  have hc (x : A) : q (algebraMap A B x) = r (red x) := fibreScalar_pullback red h ⊤ x
  let eA : (A ⧸ I) ≃+* K := (Ideal.quotientEquivAlgOfEq A hk.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hs)
  let eB : (B ⧸ I.map (algebraMap A B)) ≃+* Γ(Spec (.of K), u ⁻¹ᵁ (⊤ : Z.Opens)) :=
    (Ideal.quotientEquivAlgOfEq B hqk.symm).toRingEquiv.trans (RingHom.quotientKerEquivOfSurjective hqs)
  let qmap := Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map
  have hmap : (qmap : (A ⧸ I) → (B ⧸ I.map (algebraMap A B))) = eB.symm ∘ r ∘ eA := by
    funext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply eB.injective
    change eB (qmap (Ideal.Quotient.mk I a)) = eB (eB.symm (r (eA (Ideal.Quotient.mk I a))))
    rw [RingEquiv.apply_symm_apply, Ideal.quotientMap_mk]
    change q (algebraMap A B a) = r (red a)
    exact hc a
  have halg : Function.Bijective (algebraMap A B) :=
    bijective_algebraMap_of_flat_of_nilpotent I hinil
      (hmap.symm ▸ eB.symm.bijective.comp (hrs.comp eA.bijective))
  have : IsIso (CommRingCat.ofHom (algebraMap A B)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr halg
  have : IsAffine (⊤ : Z.Opens).toScheme := hZ
  have : IsAffine Z := IsAffine.of_isIso Z.topIso.inv
  have hspec := affineOpen_fromSpec_comp_structure p V
  change (isAffineOpen_top Z).fromSpec ≫ p = _ at hspec
  rw [IsAffineOpen.fromSpec_top] at hspec
  have : IsIso (Z.isoSpec.inv ≫ p) := hspec.symm ▸ inferInstanceAs
    (IsIso (Spec.map (CommRingCat.ofHom (algebraMap A B))))
  exact IsIso.of_isIso_comp_left Z.isoSpec.inv p

#print axioms isIso_of_flat_rational_specialFibre

end HartshorneC
