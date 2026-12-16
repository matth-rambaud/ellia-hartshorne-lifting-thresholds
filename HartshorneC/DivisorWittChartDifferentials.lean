module

public import HartshorneC.DivisorWittChartBridge
public import HartshorneC.DivisorWittChartAlgebra
public import HartshorneC.DivisorWittFrameTransition
public import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections
public import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Surjective
public import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.GeneratingFamily

/-! The ratio differentials generate the ambient cotangent sheaf on the
standard charts and on their pullbacks. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.ConormalSequenceRight
open Stacks.AlgebraicGeometry.AffineDifferentials Stacks.AlgebraicGeometry.AffineDifferentialsIso
open Stacks.AlgebraicGeometry.SectionsBaseChange

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X S : Scheme.{u}} (p : X ⟶ S) {U : X.Opens} {V : S.Opens}

/-- Over affine opens, sections of the relative differentials are spanned
by the differentials of sections of the structure sheaf. -/
theorem span_universal_d_eq_top (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hle : U ≤ p ⁻¹ᵁ V) :
    Submodule.span Γ(X, U) (Set.range fun a : Γ(X, U) =>
      (Scheme.Hom.universalRelativeDerivation p).d a) = ⊤ := by
  let c := kaehlerToSections p V U hle
  let : IsIso c := isIso_kaehlerToSections p hU hle hV
  let e := (asIso c).toLinearEquiv
  let : Algebra Γ(S, V) Γ(X, U) := (p.appLE V U hle).hom.toAlgebra
  have he (a : Γ(X, U)) : e (KaehlerDifferential.D Γ(S, V) Γ(X, U) a) =
      (Scheme.Hom.universalRelativeDerivation p).d a := kaehlerToSections_d p V U hle a
  change Submodule.span Γ(X, U) (Set.range fun a => _) = ⊤
  simp only [← he]
  change Submodule.span _ (Set.range (e.toLinearMap ∘ KaehlerDifferential.D Γ(S, V) Γ(X, U))) = _
  rw [Set.range_comp, ← Submodule.map_span, KaehlerDifferential.span_range_derivation,
    Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

variable (R : Type u) [CommRing R] (i : Fin 4)

theorem isAffineOpen_wittCoordinateOpen : IsAffineOpen (wittCoordinateOpen R i) :=
  AlgebraicGeometry.Proj.isAffineOpen_basicOpen _ _ (X_mem_one R 3 i) Nat.one_pos

theorem span_chartRatioDifferentials :
    Submodule.span Γ(wittProjectiveSpace R, wittCoordinateOpen R i)
        (Set.range fun k => (Scheme.Hom.universalRelativeDerivation (wittProjectiveStructure R)).d
          (chartFracSection R 3 i k)) = ⊤ := by
  let P := wittProjectiveSpace R
  let U := wittCoordinateOpen R i
  let p := wittProjectiveStructure R
  let d := Scheme.Hom.universalRelativeDerivation p
  let M := Submodule.span Γ(P, U) (Set.range fun k => d.d (chartFracSection R 3 i k))
  change M = ⊤
  rw [← span_universal_d_eq_top p (isAffineOpen_wittCoordinateOpen R i)
    (isAffineOpen_top _) le_top]
  refine le_antisymm (le_trans le_top (span_universal_d_eq_top p (isAffineOpen_wittCoordinateOpen R i)
    (isAffineOpen_top _) le_top).ge) (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ := (wittChartEquiv R i).surjective a
  induction b using MvPolynomial.induction_on with
  | C a =>
      change d.d (wittChartEquiv R i (MvPolynomial.C a)) ∈ M
      rw [wittChartEquiv_C, d_appLE_eq_zero _ _ d]
      exact M.zero_mem
  | add b c hb hc =>
      change d.d (wittChartEquiv R i (b + c)) ∈ M
      rw [map_add, map_add]
      exact M.add_mem hb hc
  | mul_X b k hb =>
      change d.d (wittChartEquiv R i (b * MvPolynomial.X k)) ∈ M
      rw [map_mul, d.d_mul, wittChartEquiv_X]
      exact M.add_mem (M.smul_mem _ (Submodule.subset_span ⟨k.val, rfl⟩)) (M.smul_mem _ hb)

variable {R} {C : Scheme.{u}} (j : C ⟶ wittProjectiveSpace R) {W : C.Opens}

/-- The pullbacks of the ratio differentials generate the restricted
cotangent sheaf on each affine of the source. -/
theorem span_pullbackRatios (hW : IsAffineOpen W) (hw : W ≤ j ⁻¹ᵁ wittCoordinateOpen R i) :
    Submodule.span Γ(C, W) (Set.range (pullbackRatioDifferential j i hw)) = ⊤ := by
  let E := eulerCotangent R
  let U := wittCoordinateOpen R i
  let L := localPullback j hw E
  let M := Submodule.span Γ(C, W) (Set.range (pullbackRatioDifferential j i hw))
  let : E.IsQuasicoherent := Scheme.Hom.isQuasicoherent_relativeDifferentials _
  have hs : Submodule.span Γ(C, W) (Set.range L) = ⊤ :=
    span_pullbackSection_eq_top j E (isAffineOpen_wittCoordinateOpen R i) hW hw
  change M = ⊤
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ Submodule.span Γ(wittProjectiveSpace R, U) (Set.range fun k =>
      (Scheme.Hom.universalRelativeDerivation (wittProjectiveStructure R)).d
        (chartFracSection R 3 i k)) := (span_chartRatioDifferentials R i).ge Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, rfl⟩
  | zero => rw [map_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
  | smul a b _ hb => rw [localPullback_smul]; exact M.smul_mem _ hb

/-- An ambient tangent section vanishes if it is zero on all the ratio
differentials on a chart. The affine basis detects the sheaf functional. -/
theorem ext_tangent_of_ratios (hw : W ≤ j ⁻¹ᵁ wittCoordinateOpen R i)
    {s t : Γ(dualSheaf ((Scheme.Modules.pullback j).obj (eulerCotangent R)), W)}
    (h : ∀ k, evalAt ((Scheme.Modules.pullback j).obj (eulerCotangent R)) s
      (pullbackRatioDifferential j i hw k) = evalAt ((Scheme.Modules.pullback j).obj (eulerCotangent R)) t
        (pullbackRatioDifferential j i hw k)) : s = t := by
  let E := (Scheme.Modules.pullback j).obj (eulerCotangent R)
  have hsub {V : C.Opens} (hV : IsAffineOpen V) (hVW : V ≤ W) (a : Γ(E, V)) :
      evalAt E (restrictSection hVW s) a = evalAt E (restrictSection hVW t) a := by
    have ha : a ∈ Submodule.span Γ(C, V)
        (Set.range (pullbackRatioDifferential j i (hVW.trans hw))) :=
      (span_pullbackRatios i j hV (hVW.trans hw)).ge Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem b hb =>
        obtain ⟨k, rfl⟩ := hb
        have hres : restrictSection hVW (pullbackRatioDifferential j i hw k) =
            pullbackRatioDifferential j i (hVW.trans hw) k := by
          unfold pullbackRatioDifferential localPullback pullbackSectionsHom
          change (E.presheaf.map _ ≫ E.presheaf.map _) _ = _
          rw [← Functor.map_comp]
          rfl
        rw [← hres]
        exact (evalAt_map E hVW s _).trans ((congrArg (restrictFunction hVW) (h k)).trans
          (evalAt_map E hVW t _).symm)
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x y _ _ hx hy =>
        exact (evalAt_add_right _ _ _ _).trans
          ((congrArg₂ (· + ·) hx hy).trans (evalAt_add_right _ _ _ _).symm)
    | smul a b _ hb =>
        exact (evalAt_smul_right _ _ _ _).trans
          ((congrArg (a • ·) hb).trans (evalAt_smul_right _ _ _ _).symm)
  apply dualPairing_ext
  intro V a
  have hv : V.left ≤ W := leOfHom V.hom
  apply TopCat.Presheaf.section_ext C.sheaf
  intro x hx
  obtain ⟨U, hU, hxu, hu⟩ := Opens.isBasis_iff_nbhd.mp C.isBasis_affineOpens hx
  let m : Over.mk (homOfLE (hu.trans hv)) ⟶ V := Over.homMk (homOfLE hu) (by subsingleton)
  have er := hsub hU (hu.trans hv) (restrictSection hu a)
  have hres (z : Γ(dualSheaf E, W)) :
      evalAt E (restrictSection (hu.trans hv) z) (restrictSection hu a) =
        restrictFunction hu (dualPairing E z V a) :=
    dualPairing_naturality E z m a
  have hr := (hres s).symm.trans (er.trans (hres t))
  change (C.presheaf.germ V.left x hx).hom (dualPairing E s V a) =
    (C.presheaf.germ V.left x hx).hom (dualPairing E t V a)
  exact (C.presheaf.germ_res_apply (homOfLE hu) x hxu _).symm.trans
    ((congrArg ((C.presheaf.germ U x hxu).hom) hr).trans
      (C.presheaf.germ_res_apply (homOfLE hu) x hxu _))

variable [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure R)]

/-- At every point of an affine parameter chart, one of the projective
coordinate ratios has unit derivative in the local ring. -/
theorem exists_basicOpen_ratio_derivative (hW : IsAffineOpen W)
    (hw : W ≤ j ⁻¹ᵁ wittCoordinateOpen R i)
    (E : Γ(Scheme.Hom.relativeDifferentials (j ≫ wittProjectiveStructure R), W)
      ≃ₗ[Γ(C, W)] Γ(C, W)) (x : C) (hx : x ∈ W) :
    ∃ k : Fin 4, k ≠ i ∧ x ∈ C.basicOpen
      (differentialCoefficient (j ≫ wittProjectiveStructure R) E (pullbackRatio j i hw k)) := by
  let p := wittProjectiveStructure R
  let f := (conormalShortComplex j p).g
  let L : Γ((Scheme.Modules.pullback j).obj (eulerCotangent R), W) →ₗ[Γ(C, W)] Γ(C, W) :=
    E.toLinearMap.comp (f.val.app (op W)).hom
  let : Epi f := epi_conormalShortComplex_g j p
  let : (Scheme.Hom.relativeDifferentials (j ≫ p)).IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials _
  let : (Scheme.Hom.relativeDifferentials p).IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials _
  let : (conormalShortComplex j p).X₂.IsQuasicoherent := inferInstanceAs
    (((Scheme.Modules.pullback j).obj (eulerCotangent R)).IsQuasicoherent)
  let : (conormalShortComplex j p).X₃.IsQuasicoherent := inferInstanceAs
    ((Scheme.Hom.relativeDifferentials (j ≫ p)).IsQuasicoherent)
  have hL : Function.Surjective L :=
    E.surjective.comp (surjective_app_of_epi_of_isAffineOpen f hW)
  let c (k : Fin 4) := differentialCoefficient (j ≫ p) E (pullbackRatio j i hw k)
  have hc : ∀ k, L (pullbackRatioDifferential j i hw k) = c k := by
    intro k
    exact congrArg E (conormal_app_pullbackRatioDifferential j i hw k)
  have hs : Submodule.span Γ(C, W) (Set.range c) = ⊤ := by
    rw [← show L ∘ pullbackRatioDifferential j i hw = c from funext hc, Set.range_comp,
      ← Submodule.map_span, span_pullbackRatios i j hW hw, Submodule.map_top,
      LinearMap.range_eq_top.mpr hL]
  let m := (IsLocalRing.maximalIdeal (C.presheaf.stalk x)).comap (C.presheaf.germ W x hx).hom
  have hm : m ≠ ⊤ := by
    intro hh
    have : (1 : Γ(C, W)) ∈ m := hh ▸ Submodule.mem_top
    exact one_notMem_nonunits ((IsLocalRing.mem_maximalIdeal _).mp
      (by simpa only [m, Ideal.mem_comap, map_one] using this))
  have hk : ∃ k, x ∈ C.basicOpen (c k) := by
    by_contra hn
    have hle : (Ideal.span (Set.range c)) ≤ m := by
      apply Ideal.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change (C.presheaf.germ W x hx).hom (c k) ∈ IsLocalRing.maximalIdeal _
      apply (IsLocalRing.mem_maximalIdeal _).2
      apply mem_nonunits_iff.mpr
      exact fun hu => hn ⟨k, (C.mem_basicOpen _ x hx).2 hu⟩
    exact hm (le_antisymm le_top (hs ▸ hle))
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, ?_, hk⟩
  rintro rfl
  have he : c k = 0 := by
    change differentialCoefficient (j ≫ p) E
      ((j.appLE (wittCoordinateOpen R k) W hw).hom (chartFracSection R 3 k k)) = 0
    rw [chartFracSection_self, map_one]
    change E ((Scheme.Hom.universalRelativeDerivation (j ≫ p)).d 1) = 0
    rw [← map_one ((j ≫ p).appLE ⊤ W le_top).hom,
      d_appLE_eq_zero _ _ (Scheme.Hom.universalRelativeDerivation (j ≫ p)), map_zero]
  rw [he, Scheme.basicOpen_zero] at hk
  exact hk

#print axioms span_pullbackRatios
#print axioms ext_tangent_of_ratios

end HartshorneC.WittCurve
