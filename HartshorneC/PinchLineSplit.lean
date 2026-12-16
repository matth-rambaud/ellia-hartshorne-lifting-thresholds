module

public import HartshorneC.PinchLineConfiguration
public import HartshorneC.DivisorFlat
public import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ProjectiveCohomology Stacks.Chow

namespace HartshorneC

/-- The specialization of a scheme along a surjective coefficient map
with nilpotent kernel elements is a homeomorphism on underlying spaces. -/
theorem isHomeomorph_of_nilpotent_coefficient_change {A K : Type} [CommRing A] [CommRing K]
    (red : A →+* K) (hred : Function.Surjective red) (hker : RingHom.ker red ≤ nilradical A)
    {X X₀ : Scheme} {p : X ⟶ Spec (.of A)} {p₀ : X₀ ⟶ Spec (.of K)} {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red))) : IsHomeomorph u := by
  have hclosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom red)) :=
    IsClosedImmersion.spec_of_surjective _ hred
  have hr := range_comap_of_surjective K red hred
  rw [(PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr hker] at hr
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom red)) := ⟨Set.range_eq_univ.mp hr⟩
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip hclosed
  have hs := MorphismProperty.of_isPullback (P := @Surjective) h.flip hsurj
  exact isHomeomorph_iff_isEmbedding_surjective.mpr ⟨u.isClosedEmbedding.isEmbedding, hs.surj⟩

/-- A split lifted line, together with its clopen inclusion into the original
lifted divisor and its Cartesian comparison with the special component. -/
structure ProjectiveLineComponent {A K : Type} [CommRing A] [Field K]
    (red : A →+* K) (L : LineFrame K) {X X₀ : Scheme}
    (i : X ⟶ polynomialP3 (.of A)) (u : X₀ ⟶ X) (e : polynomialP1 (.of K) ⟶ X₀) where
  lift : ProjectiveLineLift red L
  toDivisor : lift.scheme ⟶ X
  openImmersion : IsOpenImmersion toDivisor
  closedImmersion : IsClosedImmersion toDivisor
  inclusion_eq : toDivisor ≫ i = lift.inclusion
  component_cart : IsPullback lift.fibreInclusion e toDivisor u
  image_eq : Set.range toDivisor = u '' Set.range e

attribute [instance] ProjectiveLineComponent.openImmersion ProjectiveLineComponent.closedImmersion

/-- Transport a clopen special-fibre line to a flat clopen piece of the
lifted divisor, with its original projective parametrization on reduction. -/
def splitProjectiveLineComponent {A K : Type} [CommRing A] [Field K]
    (red : A →+* K) {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of A)} [IsClosedImmersion i]
    [Flat (i ≫ projModelToSpec A 3)] {i₀ : X₀ ⟶ polynomialP3 (.of K)} {u : X₀ ⟶ X}
    (h : IsPullback u i₀ i (modRed red)) (hu : IsHomeomorph u)
    {L : LineFrame K} (P : L.UnitMinor) (e : polynomialP1 (.of K) ⟶ X₀) [IsOpenImmersion e]
    (he : e ≫ i₀ = P.embedding) (hclosed : IsClosed (Set.range e)) :
    ProjectiveLineComponent red L i u e := by
  let U : X.Opens := ⟨u '' Set.range e, hu.isOpenMap _ e.isOpenEmbedding.isOpen_range⟩
  have himg : Set.range U.ι = u '' Set.range e := Scheme.Opens.range_ι U
  have hcl : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (himg.symm ▸ hu.isClosedMap _ hclosed)
  have hrange : Set.range (e ≫ u) ⊆ Set.range U.ι := by
    rw [himg]
    rintro y ⟨x, rfl⟩
    exact ⟨e x, ⟨x, rfl⟩, rfl⟩
  let g := IsOpenImmersion.lift U.ι (e ≫ u) hrange
  have hg : IsPullback g e U.ι u := by
    refine IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ _).symm ?_
    apply Opens.ext
    change Set.preimage u (Set.range U.ι) = Set.range e
    rw [himg, Set.preimage_image_eq _ hu.injective]
  have hgeom : IsPullback g P.embedding (U.ι ≫ i) (modRed red) := by
    simpa only [he] using hg.paste_vert h
  have hflat : Flat ((U.ι ≫ i) ≫ projModelToSpec A 3) := by
    rw [Category.assoc]
    infer_instance
  exact ⟨⟨P, U.toScheme, U.ι ≫ i, inferInstance, hflat, g, hgeom⟩,
    U.ι, inferInstance, hcl, rfl, hg, himg⟩

/-- A Cartesian special fibre of an embedded scheme over a principal
truncation has the same underlying topological space as the scheme. -/
theorem isHomeomorph_projectiveSpecialFibre_trunc
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of (Trunc π n))}
    {i₀ : X₀ ⟶ polynomialP3 (.of K)} {u : X₀ ⟶ X}
    (h : IsPullback u i₀ i (modRed (truncRed ρ hr hn))) : IsHomeomorph u := by
  let red := truncRed ρ hr hn
  have hnil : RingHom.ker red ≤ nilradical (Trunc π n) := by
    rw [truncRed_ker hρ hπ hr hn, Ideal.span_singleton_le_iff_mem, mem_nilradical]
    exact ⟨n, by simpa only [Algebra.algebraMap_self_apply] using
      trunc_parameter_pow_eq_zero (B := Trunc π n) π n⟩
  have hbase := h.paste_vert (isPullback_projModelToSpec (Trunc π n) K 3 red).flip
  exact isHomeomorph_of_nilpotent_coefficient_change red (truncRed_surjective hρ hr hn) hnil hbase

/-- Every labelled clopen line in the special divisor has a flat closed
lift inside the original lifted divisor over the principal truncation. -/
def splitProjectiveLineComponent_trunc
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of (Trunc π n))} [IsClosedImmersion i]
    [Flat (i ≫ projModelToSpec (Trunc π n) 3)] {i₀ : X₀ ⟶ polynomialP3 (.of K)}
    {u : X₀ ⟶ X} (h : IsPullback u i₀ i (modRed (truncRed ρ hr hn)))
    {L : LineFrame K} (P : L.UnitMinor) (e : polynomialP1 (.of K) ⟶ X₀) [IsOpenImmersion e]
    (he : e ≫ i₀ = P.embedding) (hclosed : IsClosed (Set.range e)) :
    ProjectiveLineComponent (truncRed ρ hr hn) L i u e :=
  splitProjectiveLineComponent _ h (isHomeomorph_projectiveSpecialFibre_trunc hπ hn hρ hr h)
    P e he hclosed

/-- A closed subscheme of a reduced scheme whose support is open is the
open subscheme on that support. This lets a reduced special divisor be
presented by its line inclusions and their open images. -/
theorem isOpenImmersion_of_closed_with_open_range {Z X : Scheme} [IsReduced X]
    (e : Z ⟶ X) [IsClosedImmersion e] (he : IsOpen (Set.range e)) :
    IsOpenImmersion e := by
  let U : X.Opens := ⟨Set.range e, he⟩
  have hr : Set.range U.ι = Set.range e := Scheme.Opens.range_ι U
  let g := IsOpenImmersion.lift U.ι e hr.ge
  have hg : g ≫ U.ι = e := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion (g ≫ U.ι) := hg.symm ▸ inferInstanceAs (IsClosedImmersion e)
  have : IsClosedImmersion g := IsClosedImmersion.of_comp g U.ι
  have : Surjective g := by
    constructor
    intro x
    have hx : U.ι x ∈ Set.range e := hr ▸ Set.mem_range_self x
    obtain ⟨z, hz⟩ := hx
    refine ⟨z, U.ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f : Z ⟶ X => f z) hg).trans hz
  have : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  rw [← hg]
  infer_instance

/-- An indexed family of split line lifts with its clopen decomposition of
the entire lifted divisor. -/
structure ProjectiveLineDecomposition {A K J : Type} [CommRing A] [Field K]
    (red : A →+* K) (L : J → LineFrame K) {X X₀ : Scheme}
    (i : X ⟶ polynomialP3 (.of A)) (u : X₀ ⟶ X) (e : J → (polynomialP1 (.of K) ⟶ X₀)) where
  component : ∀ j, ProjectiveLineComponent red (L j) i u (e j)
  decomposition : IsClopenDecomposition fun j ↦ (component j).toDivisor.opensRange

/-- The clopen pieces covering the special divisor lift to a disjoint
clopen cover of the thickened divisor, indexed by the same labelled lines. -/
def splitProjectiveLineDecomposition {A K J : Type} [CommRing A] [Field K]
    (red : A →+* K) {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of A)} [IsClosedImmersion i]
    [Flat (i ≫ projModelToSpec A 3)] {i₀ : X₀ ⟶ polynomialP3 (.of K)} {u : X₀ ⟶ X}
    (h : IsPullback u i₀ i (modRed red)) (hu : IsHomeomorph u)
    {L : J → LineFrame K} (P : ∀ j, (L j).UnitMinor) (e : J → (polynomialP1 (.of K) ⟶ X₀))
    [∀ j, IsOpenImmersion (e j)] (he : ∀ j, e j ≫ i₀ = (P j).embedding)
    (hdecomp : IsClopenDecomposition fun j ↦ (e j).opensRange) :
    ProjectiveLineDecomposition red L i u e := by
  let C (j : J) := splitProjectiveLineComponent red h hu (P j) (e j) (he j) (hdecomp.isClopen j).1
  refine ⟨C, ⟨?_, ?_⟩⟩
  · intro j k hjk
    apply Opens.coe_disjoint.mp
    change Disjoint (Set.range (C j).toDivisor) (Set.range (C k).toDivisor)
    rw [(C j).image_eq, (C k).image_eq]
    exact Set.disjoint_image_of_injective hu.injective (Opens.coe_disjoint.mpr (hdecomp.disjoint j k hjk))
  · apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := hu.surjective x
    obtain ⟨j, hj⟩ := hdecomp.exists_mem y
    apply Opens.mem_iSup.mpr
    refine ⟨j, ?_⟩
    change u y ∈ Set.range (C j).toDivisor
    rw [(C j).image_eq]
    exact Set.mem_image_of_mem u hj

/-- The decomposition of the special divisor gives flat projective line
lifts and their clopen decomposition over the principal truncation. -/
def splitProjectiveLineDecomposition_trunc
    {R K J : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of (Trunc π n))} [IsClosedImmersion i]
    [Flat (i ≫ projModelToSpec (Trunc π n) 3)] {i₀ : X₀ ⟶ polynomialP3 (.of K)}
    {u : X₀ ⟶ X} (h : IsPullback u i₀ i (modRed (truncRed ρ hr hn)))
    {L : J → LineFrame K} (P : ∀ j, (L j).UnitMinor) (e : J → (polynomialP1 (.of K) ⟶ X₀))
    [∀ j, IsOpenImmersion (e j)] (he : ∀ j, e j ≫ i₀ = (P j).embedding)
    (hdecomp : IsClopenDecomposition fun j ↦ (e j).opensRange) :
    ProjectiveLineDecomposition (truncRed ρ hr hn) L i u e :=
  splitProjectiveLineDecomposition _ h (isHomeomorph_projectiveSpecialFibre_trunc hπ hn hρ hr h)
    P e he hdecomp

#print axioms splitProjectiveLineComponent_trunc
#print axioms splitProjectiveLineDecomposition_trunc

end HartshorneC
