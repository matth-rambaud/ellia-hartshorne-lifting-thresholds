module

public import HartshorneC.OddFormalAffine

public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Restriction of a projective lift to the affine Legendre chart
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HartshorneC.IncidenceLegendre (affineRing affineChart family mapFamily)

namespace HartshorneC.OddLegendre.FormalChart

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Change of coefficients with a prescribed value of the resulting parameter. -/
def affineMapTo (f : R →+* S) (param : R) {param₀ : S} (h : f param = param₀) :
    affineRing param ⟶ affineRing param₀ :=
  IncidenceLegendre.affineMap f param ≫ eqToHom (congrArg (fun x : S => affineRing x) h)

/-- Change of coefficients on the projective curve with a prescribed value of
the resulting parameter. -/
def familyMapTo (f : R →+* S) (param : R) {param₀ : S} (h : f param = param₀) :
    (family param₀).total ⟶ (family param).total :=
  eqToHom (congrArg (fun x : S => (family x).total) h.symm) ≫ mapFamily f param

theorem affineChart_familyMapTo (f : R →+* S) (param : R) {param₀ : S} (h : f param = param₀) :
    affineChart param₀ ≫ familyMapTo f param h = Spec.map (affineMapTo f param h) ≫ affineChart param := by
  subst param₀
  simpa only [affineMapTo, familyMapTo, eqToHom_refl, Category.comp_id, Category.id_comp] using
    IncidenceLegendre.affineChart_mapFamily f param

private theorem isPullback_familyMapTo (f : R →+* S) (param : R) {param₀ : S} (h : f param = param₀) :
    IsPullback (familyMapTo f param h) (family param₀).map (family param).map
      (Spec.map (CommRingCat.ofHom f)) := by
  subst param₀
  simpa only [familyMapTo, eqToHom_refl, Category.id_comp] using IncidenceLegendre.isPullback_mapFamily f param

private theorem isPullback_affineChart_familyMapTo (f : R →+* S) (param : R)
    {param₀ : S} (h : f param = param₀) :
    IsPullback (Spec.map (affineMapTo f param h)) (affineChart param₀)
      (affineChart param) (familyMapTo f param h) := by
  subst param₀
  simpa only [affineMapTo, familyMapTo, eqToHom_refl, Category.comp_id, Category.id_comp] using
    IncidenceLegendre.isPullback_affineChart_mapFamily f param

private theorem surjective_specMap (f : R →+* S) (hs : Function.Surjective f)
    (hn : ∀ r, f r = 0 → IsNilpotent r) : Surjective (Spec.map (CommRingCat.ofHom f)) := by
  constructor
  change Function.Surjective (PrimeSpectrum.comap f)
  intro x
  have hx : x ∈ Set.range (PrimeSpectrum.comap f) := by
    rw [range_comap_of_surjective S f hs]
    intro r hr
    obtain ⟨n, hn'⟩ := hn r hr
    exact x.isPrime.mem_of_pow_mem n (hn' ▸ x.asIdeal.zero_mem)
  exact hx

private theorem surjective_affineMapTo (f : R →+* S) (hs : Function.Surjective f)
    (hn : ∀ r, f r = 0 → IsNilpotent r) (param : R) {param₀ : S} (hp : f param = param₀) :
    Surjective (Spec.map (affineMapTo f param hp)) := by
  have hbase := surjective_specMap f hs hn
  have hproj : Surjective (familyMapTo f param hp) := MorphismProperty.of_isPullback
    (P := @Surjective) (isPullback_familyMapTo f param hp).flip hbase
  exact MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_affineChart_familyMapTo f param hp).flip hproj

private theorem range_affineLift (f : R →+* S) (hs : Function.Surjective f)
    (hn : ∀ r, f r = 0 → IsNilpotent r) {paramW paramW' : R} {param param' : S}
    (hp : f paramW = param) (hp' : f paramW' = param')
    (F : (family paramW).total ⟶ (family paramW').total)
    (F₀ : (family param).total ⟶ (family param').total)
    (g₀ : affineRing param' ⟶ affineRing param)
    (hred : familyMapTo f paramW hp ≫ F = F₀ ≫ familyMapTo f paramW' hp')
    (hchart : affineChart param ≫ F₀ = Spec.map g₀ ≫ affineChart param') :
    Set.range (affineChart paramW ≫ F) ⊆ Set.range (affineChart paramW') := by
  have surj := surjective_affineMapTo f hs hn paramW hp
  have e : Spec.map (affineMapTo f paramW hp) ≫ affineChart paramW ≫ F =
      Spec.map g₀ ≫ Spec.map (affineMapTo f paramW' hp') ≫ affineChart paramW' := by
    rw [← Category.assoc, ← affineChart_familyMapTo, Category.assoc, hred, ← Category.assoc,
      hchart, Category.assoc, affineChart_familyMapTo]
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := surj.surj x
  refine ⟨Spec.map (affineMapTo f paramW' hp') (Spec.map g₀ z), ?_⟩
  simpa only [Scheme.Hom.comp_apply] using (congrArg (fun g : _ => g z) e).symm

/-- A projective morphism over a nilpotent thickening whose special fibre maps
the affine chart to the affine chart has an affine pullback. This pullback
reduces to the prescribed special-fibre ring homomorphism. -/
theorem exists_affineLift (f : R →+* S) (hs : Function.Surjective f)
    (hn : ∀ r, f r = 0 → IsNilpotent r) {paramW paramW' : R} {param param' : S}
    (hp : f paramW = param) (hp' : f paramW' = param')
    (F : (family paramW).total ⟶ (family paramW').total)
    (F₀ : (family param).total ⟶ (family param').total)
    (g₀ : affineRing param' ⟶ affineRing param)
    (hbase : F ≫ (family paramW').map = (family paramW).map)
    (hred : familyMapTo f paramW hp ≫ F = F₀ ≫ familyMapTo f paramW' hp')
    (hchart : affineChart param ≫ F₀ = Spec.map g₀ ≫ affineChart param') :
    ∃ G : AffineRing paramW' →ₐ[R] AffineRing paramW,
      Spec.map (CommRingCat.ofHom G.toRingHom) ≫ affineChart paramW' = affineChart paramW ≫ F ∧
      (affineMapTo f paramW hp).hom.comp G.toRingHom =
        g₀.hom.comp (affineMapTo f paramW' hp').hom := by
  let Gscheme := IsOpenImmersion.lift (affineChart paramW') (affineChart paramW ≫ F)
    (range_affineLift f hs hn hp hp' F F₀ g₀ hred hchart)
  let G := Spec.preimage Gscheme
  have hG : Spec.map G ≫ affineChart paramW' = affineChart paramW ≫ F := by
    exact (congrArg (fun g => g ≫ affineChart paramW') (Spec.map_preimage Gscheme)).trans
      (IsOpenImmersion.lift_fac _ _ _)
  have hc : CommRingCat.ofHom (algebraMap R ((IncidenceLegendre.curve paramW').toAffine.CoordinateRing)) ≫ G =
      CommRingCat.ofHom (algebraMap R ((IncidenceLegendre.curve paramW).toAffine.CoordinateRing)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← IncidenceLegendre.affineChart_projection, ← Category.assoc, hG,
      Category.assoc, hbase, IncidenceLegendre.affineChart_projection]
  let GR : AffineRing paramW' →ₐ[R] AffineRing paramW :=
    { G.hom with commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) r }
  refine ⟨GR, hG, ?_⟩
  have hg : G ≫ affineMapTo f paramW hp = affineMapTo f paramW' hp' ≫ g₀ := by
    apply Spec.map_injective
    apply (cancel_mono (affineChart paramW')).mp
    rw [Spec.map_comp_assoc, Spec.map_comp_assoc, hG, ← Category.assoc, ← affineChart_familyMapTo,
      Category.assoc, hred, ← Category.assoc, hchart, Category.assoc, affineChart_familyMapTo]
  exact congrArg CommRingCat.Hom.hom hg

#print axioms exists_affineLift

end HartshorneC.OddLegendre.FormalChart
