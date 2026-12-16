module

public import HartshorneC.IncidenceOddInterpolation
public import HartshorneC.IncidenceOddProjective
public import HartshorneC.ProjectiveModel
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

public import StacksFrontier.AlgebraicGeometry.Variety.SmoothOverField.InvertibleGlobalGeneration
public import StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple
public import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
public import StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.TensorPowerTensor
public import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
public import StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.Affine
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Pullback
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Canonical

/-! Generating sections and specialization of morphisms to projective three-space. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveFromSections Stacks.ProjectiveCohomology
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule)

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false

/-- The projective space defined by base change from the integral model
identifies with the relative projective space used for generating sections. -/
def projectionSpaceIso (R : CommRingCat) : P3 R ≅ projectiveSpaceOverRing 3 R :=
  projectiveModelIso R ≪≫ projModelIso R 3

@[reassoc]
theorem projectionSpaceIso_hom_structure (R : CommRingCat) :
    (projectionSpaceIso R).hom ≫
      pullback.fst (terminal.from (Spec R))
        (terminal.from (projectiveSpaceAtUniverse 3)) = structureMap R := by
  rw [projectionSpaceIso, Iso.trans_hom, Category.assoc]
  exact (congrArg (fun g => (projectiveModelIso R).hom ≫ g)
    (projModelIso_hom_structureMorphism R 3)).trans (projectiveModelIso_hom_structure R)

@[reassoc]
theorem projectionSpaceIso_hom_naturality {R S : CommRingCat} (red : R ⟶ S) :
    ambientMap red ≫ (projectionSpaceIso R).hom =
      (projectionSpaceIso S).hom ≫ projectiveSpaceOverRingMap 3 red := by
  simp only [projectionSpaceIso, Iso.trans_hom, Category.assoc,
    projectiveModelIso_hom_naturality_assoc, projModelMap_comp_projModelIso_hom]
  rfl

/-- The projective morphism attached to four generating sections. -/
def projectionOfSections {R : CommRingCat} {X : Scheme} (f : X ⟶ Spec R)
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s) : X ⟶ P3 R :=
  toProjectiveSpaceOver s hs f ≫ (projectionSpaceIso R).inv

@[reassoc]
theorem projectionOfSections_structure {R : CommRingCat} {X : Scheme}
    (f : X ⟶ Spec R) {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s) :
    projectionOfSections f s hs ≫ structureMap R = f := by
  rw [← projectionSpaceIso_hom_structure R]
  simp [projectionOfSections, toProjectiveSpaceOver_fst]

/-- The projective morphism defined by four generating sections of an
ample invertible module on a proper scheme over an affine base is finite. -/
theorem isFinite_projectionOfSections {R : CommRingCat} {X : Scheme}
    (f : X ⟶ Spec R) [IsProper f] {L : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] (hL : Scheme.Modules.IsAmple X L)
    (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s) :
    IsFinite (projectionOfSections f s hs) := by
  let g := toProjectiveSpaceOver s hs f
  let struct : projectiveSpaceOverRing 3 R ⟶ Spec R := pullback.fst _ _
  let : (projectiveSpaceOverRing 3 R).IsSeparated := isSeparated_projectiveSpaceOver 3 (Spec R)
  have hc : g ≫ struct = f := toProjectiveSpaceOver_fst s hs f
  let : IsSeparated (struct ≫ terminal.from (Spec R)) := by
    rw [terminal.hom_ext (struct ≫ terminal.from (Spec R)) (terminal.from _)]
    infer_instance
  let : IsSeparated struct := IsSeparated.of_comp struct (terminal.from (Spec R))
  let : IsProper (g ≫ struct) := hc.symm ▸ (inferInstance : IsProper f)
  have hproper : IsProper g := IsProper.of_comp g struct
  have haff : IsAffineHom g := by
    refine isAffineHom_of_forall_exists_isAffineOpen _ fun y => ?_
    have hy : y ∈ ⨆ i, projectiveSpaceOver.standardChart 3 (Spec R) i := by
      rw [projectiveSpaceOver.iSup_standardChart]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    refine ⟨projectiveSpaceOver.standardChart 3 (Spec R) i, hi, ?_, ?_⟩
    · change IsAffineOpen (chartAtUniverse 3 R (ULift.up i))
      simpa using isAffineOpen_iInf_chartAtUniverse 3 R (fun _ : Fin 1 => ULift.up i)
    · rw [Stacks.AmpleImmersionReduction.preimage_standardChart s hs g
        (ι_toProjectiveSpaceOver s hs f) i]
      exact Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple L
        ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr hL)
        (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ f) (s i)
  have : IsFinite g := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hproper, haff⟩
  change IsFinite (g ≫ (projectionSpaceIso R).inv)
  infer_instance

#print axioms isFinite_projectionOfSections

/-- Pulling back the sections gives the projective morphism on the
changed base. -/
theorem projectionOfSections_specialization {R S : CommRingCat} {X Y : Scheme}
    (red : R ⟶ S) (f : X ⟶ Spec R) (f₀ : Y ⟶ Spec S) (r : Y ⟶ X)
    (hr : r ≫ f = f₀ ≫ Spec.map red)
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    [Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback r).obj L)]
    (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (hs₀ : GeneratesStalks fun i => pullbackGlobalSections r L (s i)) :
    r ≫ projectionOfSections f s hs =
      projectionOfSections f₀ (fun i => pullbackGlobalSections r L (s i)) hs₀ ≫
        ambientMap red := by
  apply (cancel_mono (projectionSpaceIso R).hom).mp
  simp only [projectionOfSections, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    projectionSpaceIso_hom_naturality, Iso.inv_hom_id_assoc]
  exact (comp_toProjectiveSpaceOver s hs f hr hs₀).symm

/-- Generation can be tested after a surjective change of source. -/
theorem generatesStalks_of_surjective_pullback {X Y : Scheme} (r : Y ⟶ X)
    (hr : Function.Surjective r) {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    [Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback r).obj L)]
    (s : Fin 4 → Γ(L, ⊤))
    (hs₀ : GeneratesStalks fun i => pullbackGlobalSections r L (s i)) :
    GeneratesStalks s := by
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem s fun x => ?_
  obtain ⟨y, rfl⟩ := hr x
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks _ hs₀ y
  refine ⟨i, (Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff r L (s i) y).mp ?_⟩
  have he : pullbackGlobalSections r L (s i) =
      Stacks.NonvanishingPullback.pullbackGlobalSection r L (s i) := by
    change ((Scheme.Modules.pullback r).obj L).presheaf.map
      (eqToHom (show r ⁻¹ᵁ (⊤ : X.Opens) = ⊤ from rfl)).op
      (Stacks.NonvanishingPullback.pullbackGlobalSection r L (s i)) = _
    exact Functor.map_id_apply _ _ _
  change y ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback r).obj L)
    (pullbackGlobalSections r L (s i)) at hi
  rwa [he] at hi

/-- If sections extend across a surjective specialization, a generating tuple
on the special fibre extends and defines a lift of its projective morphism. -/
theorem exists_projection_lift_of_surjective_sections {R S : CommRingCat} {X Y : Scheme}
    (red : R ⟶ S) (f : X ⟶ Spec R) (f₀ : Y ⟶ Spec S) (r : Y ⟶ X)
    (hr : r ≫ f = f₀ ≫ Spec.map red) (hrsurj : Function.Surjective r)
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    [Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback r).obj L)]
    (hL : Function.Surjective (pullbackGlobalSections r L))
    (s₀ : Fin 4 → Γ((Scheme.Modules.pullback r).obj L, ⊤)) (hs₀ : GeneratesStalks s₀) :
    ∃ F : X ⟶ P3 R, F ≫ structureMap R = f ∧
      r ≫ F = projectionOfSections f₀ s₀ hs₀ ≫ ambientMap red := by
  choose s hs using fun i => hL (s₀ i)
  have he : (fun i => pullbackGlobalSections r L (s i)) = s₀ := funext hs
  have hp : GeneratesStalks fun i => pullbackGlobalSections r L (s i) := he.symm ▸ hs₀
  let hg := generatesStalks_of_surjective_pullback r hrsurj s hp
  refine ⟨projectionOfSections f s hg, projectionOfSections_structure f s hg, ?_⟩
  rw [projectionOfSections_specialization red f f₀ r hr s hg hp]
  exact congrArg (fun g => g ≫ ambientMap red)
    (by congr)

/-- On a proper scheme over a Noetherian affine base, every four-section
projective morphism from the restricted high twist lifts across a surjective
closed immersion. -/
theorem exists_eventually_projection_lift
    {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R]
    {X Y : Scheme} [HasExt X.Modules]
    (red : R →+* S) (f : X ⟶ Spec (.of R)) [IsProper f] (f₀ : Y ⟶ Spec (.of S))
    (r : Y ⟶ X) [IsClosedImmersion r] (hr : r ≫ f = f₀ ≫ Spec.map (CommRingCat.ofHom red))
    (hrsurj : Function.Surjective r)
    (A H : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    [Stacks.Ample.IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H)
    (q : ℕ) (hq : 0 < q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((q * n : ℕ) : ℤ)
      letI : Stacks.Ample.IsInvertibleModule X L :=
        IncidenceGraphTwist.isInvertible_twistModule H A _
      letI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback r).obj L) :=
        Stacks.InvertiblePullback.isInvertibleModule_pullback r L
      ∀ (s₀ : Fin 4 → Γ((Scheme.Modules.pullback r).obj L, ⊤)) (hs₀ : GeneratesStalks s₀),
        ∃ F : X ⟶ P3 (.of R), F ≫ structureMap (.of R) = f ∧
          r ≫ F = projectionOfSections f₀ s₀ hs₀ ≫ ambientMap (CommRingCat.ofHom red) := by
  obtain ⟨N, hN⟩ :=
    exists_surjective_pullbackGlobalSections_twist f r A H hH q hq
  refine ⟨N, ?_⟩
  intro n hn L s₀ hs₀
  let : Stacks.Ample.IsInvertibleModule X L :=
    IncidenceGraphTwist.isInvertible_twistModule H A _
  let : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback r).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback r L
  have hs : Function.Surjective (pullbackGlobalSections r L) := hN n hn
  exact exists_projection_lift_of_surjective_sections (CommRingCat.ofHom red) f f₀ r hr hrsurj hs s₀ hs₀

/-- Four sections suffice to generate a globally generated line bundle on a
surface over an infinite field. -/
theorem exists_four_generatingSections {k : Type} [Field k] [Infinite k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim X = 2)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤))) :
    ∃ s : Fin 4 → Γ(L, ⊤), GeneratesStalks s := by
  classical
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  let : Module k Γ(L, ⊤) := Module.compHom _ (algebraMap k Γ(X, ⊤))
  obtain ⟨W, hfin, hdimW, hW⟩ :=
    exists_submodule_generatingSections_finrank_le_dimension_add_one k X f L Γ(L, ⊤)
      (LinearMap.id : Γ(L, ⊤) →ₗ[k] Γ(L, ⊤))
      (epi_freeHomEquiv_symm_of_generatesStalks _ hL)
  let : FiniteDimensional k W := hfin
  let b := Module.finBasis k W
  have hn : Module.finrank k W ≤ 3 := by simpa [hdim] using hdimW
  let s : Fin 4 → Γ(L, ⊤) := fun i =>
    if h : i.val < Module.finrank k W then (b ⟨i.val, h⟩).val else 0
  have hgen : GeneratesStalks (fun w : W => w.val) :=
    generatesStalks_of_epi_freeHomEquiv_symm _ hW
  refine ⟨s, generatesStalks_fin_of_mem_span f L s _ hgen ?_⟩
  intro w
  have hle : Submodule.span k (Set.range b) ≤
      (Submodule.span k (Set.range s)).comap W.subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Fin.castLE (hn.trans (by decide)) i, by simp [s, i.isLt]⟩
  apply hle
  rw [b.span_eq]
  exact Submodule.mem_top

/-- The pullback of a sufficiently high ample twist to a surface over an
infinite field is generated by four sections. -/
theorem exists_eventually_four_generatingSections
    {k : Type} [Field k] [Infinite k] {X Y : Scheme}
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim Y = 2) (r : Y ⟶ X)
    (A H : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    [Stacks.Ample.IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H)
    (q : ℕ) (hq : 0 < q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((q * n : ℕ) : ℤ)
      letI : Stacks.Ample.IsInvertibleModule X L :=
        IncidenceGraphTwist.isInvertible_twistModule H A _
      letI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback r).obj L) :=
        Stacks.InvertiblePullback.isInvertibleModule_pullback r L
      ∃ s₀ : Fin 4 → Γ((Scheme.Modules.pullback r).obj L, ⊤), GeneratesStalks s₀ := by
  obtain ⟨N, hN⟩ :=
    Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple H
      ((Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH) A
      (Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule A)
      (Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule A)
  refine ⟨N.toNat, ?_⟩
  intro n hn L
  let : Stacks.Ample.IsInvertibleModule X L :=
    IncidenceGraphTwist.isInvertible_twistModule H A _
  let M := (Scheme.Modules.pullback r).obj L
  let : Stacks.Ample.IsInvertibleModule Y M :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback r L
  have hn' : N ≤ ((q * n : ℕ) : ℤ) := by
    have := hn.trans (Nat.le_mul_of_pos_left n hq)
    omega
  obtain ⟨σ', _⟩ := hN _ hn'
  let e := Stacks.AmplePullbackPart1.tensorIsoTensorModules X A
    (Stacks.Ample.tensorPowModule X H ((q * n : ℕ) : ℤ))
  have : Epi (C := SheafOfModules X.ringCatSheaf) e.hom :=
    ⟨fun g h hgh => (cancel_epi (C := X.Modules) e.hom).1 hgh⟩
  let σ : L.GeneratingSections := σ'.ofEpi e.hom
  let s : σ.I → Γ(L, ⊤) := fun i =>
    Stacks.NonvanishingSpelling.sectionsEquiv X L (σ.s i)
  have hs : GeneratesStalks s :=
    generatesStalks_of_epi_freeHomEquiv_symm s (by simpa only [s, Equiv.symm_apply_apply] using σ.epi)
  have hp := generatesStalks_pullbackGlobalSections r L s hs
  refine exists_four_generatingSections f hdim M ?_
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks _ hp x
  exact ⟨pullbackGlobalSections r L (s i), hi⟩

#print axioms exists_eventually_four_generatingSections
#print axioms exists_four_generatingSections
#print axioms exists_eventually_projection_lift

namespace OddSplit

open HartshorneC.IncidenceLegendre HartshorneC.OddGraph

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

/-- A tuple chosen on the special Legendre product lifts to the Witt product
in every sufficiently high positive multiple of a lifted ample twist. -/
theorem exists_eventually_witt_projection_lift (θ θ' : W₂) {a' : k}
    (hθ' : red θ' = a')
    (A H : (product θ θ').Modules)
    [Stacks.Ample.IsInvertibleModule (product θ θ') A]
    [Stacks.Ample.IsInvertibleModule (product θ θ') H]
    (hH : Scheme.Modules.IsAmple (product θ θ') H)
    (q : ℕ) (hq : 0 < q) :
    let X := product θ θ'
    let Y := product (red θ) a'
    let r := productSpecialization p k θ θ' hθ'
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((q * n : ℕ) : ℤ)
      letI : Stacks.Ample.IsInvertibleModule X L :=
        IncidenceGraphTwist.isInvertible_twistModule H A _
      letI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback r).obj L) :=
        Stacks.InvertiblePullback.isInvertibleModule_pullback r L
      ∀ (s₀ : Fin 4 → Γ((Scheme.Modules.pullback r).obj L, ⊤)) (hs₀ : GeneratesStalks s₀),
        ∃ F : X ⟶ P3 (.of W₂), F ≫ structureMap (.of W₂) = productProjection θ θ' ∧
          r ≫ F = projectionOfSections (productProjection (red θ) a') s₀ hs₀ ≫
            ambientMap (CommRingCat.ofHom red) := by
  intro X Y r
  let : IsNoetherianRing W₂ := isNoetherianRing_witt p k
  let : IsProper (productProjection θ θ') := (isProjective_productProjection θ θ').isProper
  have := Scheme.Modules.hasDerivedCategory X
  let : HasExt.{0} X.Modules := hasExt_of_hasDerivedCategory X.Modules
  have hpb := isPullback_productSpecialization p k θ θ' hθ'
  let : IsClosedImmersion r := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    hpb.flip (isClosedImmersion_wittReductionSpec p k)
  let : Subsingleton (Spec (CommRingCat.of W₂)) := subsingleton_spec_witt p k
  have hred : Surjective (wittReductionSpec p k) :=
    ⟨Function.surjective_to_subsingleton _⟩
  let : Surjective r := MorphismProperty.of_isPullback (P := @Surjective) hpb.flip hred
  exact exists_eventually_projection_lift red (productProjection θ θ')
    (productProjection (red θ) a') r hpb.w r.surjective A H hH q hq

/-- The projective Witt product with special fibre of dimension two admits a
morphism to projective three-space obtained from four sections of a high
ample twist. Its special-fibre morphism is compatible with reduction. -/
theorem exists_witt_projection_of_ample [Infinite k] (θ θ' : W₂) {a' : k}
    (hθ' : red θ' = a') (hdim : topologicalKrullDim (product (red θ) a') = 2)
    (A H : (product θ θ').Modules)
    [Stacks.Ample.IsInvertibleModule (product θ θ') A]
    [Stacks.Ample.IsInvertibleModule (product θ θ') H]
    (hH : Scheme.Modules.IsAmple (product θ θ') H)
    (q : ℕ) (hq : 0 < q) :
    ∃ (F : product θ θ' ⟶ P3 (.of W₂))
      (F₀ : product (red θ) a' ⟶ P3 (.of k)),
      F ≫ structureMap (.of W₂) = productProjection θ θ' ∧
      F₀ ≫ structureMap (.of k) = productProjection (red θ) a' ∧
      productSpecialization p k θ θ' hθ' ≫ F =
        F₀ ≫ ambientMap (CommRingCat.ofHom red) := by
  let f₀ := productProjection (red θ) a'
  let r := productSpecialization p k θ θ' hθ'
  let : IsProper f₀ := (isProjective_productProjection (red θ) a').isProper
  obtain ⟨N, hN⟩ := exists_eventually_witt_projection_lift p k θ θ' hθ' A H hH q hq
  obtain ⟨M, hM⟩ := exists_eventually_four_generatingSections f₀ hdim r A H hH q hq
  obtain ⟨s₀, hs₀⟩ := hM (max N M) (le_max_right N M)
  obtain ⟨F, hF, hrF⟩ := hN (max N M) (le_max_left N M) s₀ hs₀
  exact ⟨F, projectionOfSections f₀ s₀ hs₀, hF, projectionOfSections_structure f₀ s₀ hs₀, hrF⟩

/-- The special Legendre product of dimension two admits a finite morphism
to projective three-space that extends to the Witt product. -/
theorem exists_witt_liftable_finite_projection [Infinite k] (θ θ' : W₂) {a' : k}
    (hθ' : red θ' = a') (hdim : topologicalKrullDim (product (red θ) a') = 2)
    (H : (product θ θ').Modules)
    [Stacks.Ample.IsInvertibleModule (product θ θ') H]
    (hH : Scheme.Modules.IsAmple (product θ θ') H) :
    ∃ (F : product θ θ' ⟶ P3 (.of W₂))
      (F₀ : product (red θ) a' ⟶ P3 (.of k)),
      IsFinite F₀ ∧ F ≫ structureMap (.of W₂) = productProjection θ θ' ∧
      F₀ ≫ structureMap (.of k) = productProjection (red θ) a' ∧
      productSpecialization p k θ θ' hθ' ≫ F =
        F₀ ≫ ambientMap (CommRingCat.ofHom red) := by
  let X := product θ θ'
  let Y := product (red θ) a'
  let f₀ := productProjection (red θ) a'
  let r := productSpecialization p k θ θ' hθ'
  let : IsProper f₀ := (isProjective_productProjection (red θ) a').isProper
  let : IsClosedImmersion r := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_productSpecialization p k θ θ' hθ').flip (isClosedImmersion_wittReductionSpec p k)
  obtain ⟨N, hN⟩ :=
    exists_eventually_witt_projection_lift p k θ θ' hθ' H H hH 1 Nat.one_pos
  obtain ⟨M, hM⟩ :=
    exists_eventually_four_generatingSections f₀ hdim r H H hH 1 Nat.one_pos
  let n := max N M
  obtain ⟨s₀, hs₀⟩ := hM n (le_max_right N M)
  obtain ⟨F, hF, hrF⟩ := hN n (le_max_left N M) s₀ hs₀
  let L := twistModule X H H ((1 * n : ℕ) : ℤ)
  let : Stacks.Ample.IsInvertibleModule X L :=
    IncidenceGraphTwist.isInvertible_twistModule H H _
  let M₀ := (Scheme.Modules.pullback r).obj L
  let : Stacks.Ample.IsInvertibleModule Y M₀ :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback r L
  let d : ℕ := 1 + 1 * n
  let e : L ≅ Stacks.Ample.tensorPowModule X H (d : ℤ) :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso X
      (Stacks.Ample.tensorPowModuleOneIso X H).symm (Iso.refl _) ≪≫
      Stacks.Ample.tensorPowModuleAddIso X H 1 _ ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X H (by push_cast; rfl)
  have hamp : Scheme.Modules.IsAmple X L := by
    refine (Stacks.AmpleBridge.isAmple_iff_isAmple X L).mp
      ((Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mpr ?_)
    exact Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple H d
      (Nat.le_add_right 1 (1 * n)) ((Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH)
  have hamp₀ : Scheme.Modules.IsAmple Y M₀ :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion r L hamp
  exact ⟨F, projectionOfSections f₀ s₀ hs₀, isFinite_projectionOfSections f₀ hamp₀ s₀ hs₀,
    hF, projectionOfSections_structure f₀ s₀ hs₀, hrF⟩

#print axioms exists_witt_liftable_finite_projection
#print axioms exists_witt_projection_of_ample
#print axioms exists_eventually_witt_projection_lift

end OddSplit

end HartshorneC
