module

public import HartshorneC.DivisorLegendreDifferentialFormalPullback
public import HartshorneC.DivisorLegendreDifferentialObstruction
public import HartshorneC.IncidenceLegendreDifferentialPullback
public import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.AffineGenerators

/-! Formal evaluation of the global normalized differential after
pullback by a morphism of Legendre cubics. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open HartshorneC.OddLegendre
open HartshorneC.IncidenceLegendre (pullDifferential pullGlobalDifferential)

namespace HartshorneC.DivisorLegendre

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X Y S T : Scheme.{u}}

local notation "Ω" => Scheme.Hom.relativeDifferentials

/-- Pullback of a relative differential commutes with restriction on
both sides of a square of schemes. -/
theorem pullDifferential_restrict_opens
    (g : X ⟶ Y) (f : Y ⟶ S) (f' : X ⟶ T) (b : T ⟶ S) (hb : g ≫ f = f' ≫ b)
    {U U' : Y.Opens} {V V' : X.Opens} (hU : U' ≤ U) (hV : V' ≤ V)
    (h : V ≤ g ⁻¹ᵁ U) (h' : V' ≤ g ⁻¹ᵁ U') (ω : Γ(Ω f, U)) :
    (Ω f').presheaf.map (homOfLE hV).op (pullDifferential g f f' b hb U V h ω) =
      pullDifferential g f f' b hb U' V' h' ((Ω f).presheaf.map (homOfLE hU).op ω) := by
  let c := Scheme.Hom.relativeDifferentialsMap g f f' b hb
  change (Ω f').val.map (homOfLE hV).op
      (c.val.app (op V) (Scheme.Modules.pullbackSection g (Ω f) U V h ω)) =
    c.val.app (op V') (Scheme.Modules.pullbackSection g (Ω f) U' V' h'
      ((Ω f).val.map (homOfLE hU).op ω))
  rw [← PresheafOfModules.naturality_apply c.val, Stacks.Conormal.pullbackSection_restrict_target]
  exact congrArg (c.val.app (op V'))
    (Stacks.Conormal.pullbackSection_restrict_source g (Ω f) U U' hU V' h' ω)

/-- The pullback is semilinear over the ring map on any smaller open of
the source, as well as over the full inverse image. -/
theorem pullDifferential_smul_on_open
    (g : X ⟶ Y) (f : Y ⟶ S) (f' : X ⟶ T) (b : T ⟶ S) (hb : g ≫ f = f' ≫ b)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ g ⁻¹ᵁ U)
    (a : Γ(Y, U)) (ω : Γ(Ω f, U)) :
    pullDifferential g f f' b hb U V h (a • ω) =
      g.appLE U V h a • pullDifferential g f f' b hb U V h ω := by
  let r := ((Ω f').presheaf.map (homOfLE h).op).hom
  have he := congrArg r (IncidenceLegendre.pullDifferential_smul g f f' b hb U a ω)
  have hr (w : Γ(Ω f, U)) :
      r (pullDifferential g f f' b hb U (g ⁻¹ᵁ U) le_rfl w) =
        pullDifferential g f f' b hb U V h w := by
    have hc := pullDifferential_restrict_opens g f f' b hb (le_rfl : U ≤ U) h le_rfl h w
    have hid : (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) := Subsingleton.elim _ _
    have hm : (Ω f).presheaf.map (homOfLE (le_rfl : U ≤ U)).op = 𝟙 _ :=
      (congrArg (Ω f).presheaf.map hid).trans ((Ω f).presheaf.map_id _)
    rw [hm, ConcreteCategory.id_apply] at hc
    exact hc
  change r (pullDifferential g f f' b hb U (g ⁻¹ᵁ U) le_rfl (a • ω)) =
    r (g.app U a • pullDifferential g f f' b hb U (g ⁻¹ᵁ U) le_rfl ω) at he
  rw [hr] at he
  change _ = (Ω f').presheaf.map (homOfLE h).op
    (g.app U a • pullDifferential g f f' b hb U (g ⁻¹ᵁ U) le_rfl ω) at he
  rw [Scheme.Modules.map_smul] at he
  exact he.trans
    (congrArg ((g.appLE U V h a) • ·) (hr ω))

variable {R : Type u} [CommRing R]

local notation "E[" p "]" => projOf (IncidenceLegendre.curve p)
local notation "J[" p "]" => chartZ (IncidenceLegendre.curve p)

/-- The affine restriction square gives the required inclusion of opens. -/
theorem affineOpen_le_preimage_of_square {param param' : R}
    (g : E[param] ⟶ E[param'])
    (G : IncidenceLegendre.affineRing param' ⟶ IncidenceLegendre.affineRing param)
    (hg : J[param] ≫ g = Spec.map G ≫ J[param']) :
    affineOpen param ≤ g ⁻¹ᵁ affineOpen param' := by
  change J[param] ''ᵁ ⊤ ≤ g ⁻¹ᵁ (J[param'] ''ᵁ ⊤)
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.image_top_eq_opensRange]
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  change g (J[param] y) ∈ (J[param']).opensRange
  rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
  exact ⟨Spec.map G y, rfl⟩

/-- The pullback of the global regular differential gives the substituted
normalized form after formal evaluation. -/
theorem seriesCoefficient_pullGlobalForm {param a param' a' : R}
    (s : FormalChart param a) (t : FormalChart param' a')
    (g : E[param] ⟶ E[param'])
    (G : FormalChart.AffineRing param' →ₐ[R] FormalChart.AffineRing param)
    (hg : J[param] ≫ g = Spec.map (CommRingCat.ofHom G.toRingHom) ≫ J[param'])
    (hb : g ≫ legendreMap param' = legendreMap param ≫ 𝟙 _)
    (hΔ : IsUnit (IncidenceLegendre.curve param').Δ)
    {u : PowerSeries R} {hu : PowerSeries.HasSubst u}
    (hG : s.toPowerSeries.comp G = (PowerSeries.substAlgHom hu).comp t.toPowerSeries) :
    seriesCoefficient param (formalSeriesHom param s) (formalSeriesHom_constant param s)
      (resDifferential param (le_top : affineOpen param ≤ ⊤)
        (pullGlobalDifferential g (legendreMap param') (legendreMap param) (𝟙 _) hb
          (globalForm param' hΔ))) =
      (t.differential : PowerSeries R).subst u * PowerSeries.derivative u := by
  let h := affineOpen_le_preimage_of_square g (CommRingCat.ofHom G.toRingHom) hg
  let gΩ := pullDifferential g (legendreMap param') (legendreMap param) (𝟙 _) hb
    (affineOpen param') (affineOpen param) h
  have hr := pullDifferential_restrict_opens g (legendreMap param') (legendreMap param)
    (𝟙 _) hb (le_top : affineOpen param' ≤ ⊤) (le_top : affineOpen param ≤ ⊤)
    (by simp) h (globalForm param' hΔ)
  have he := congrArg gΩ (globalForm_affine param' hΔ)
  change pullDifferential g (legendreMap param') (legendreMap param) (𝟙 _) hb
      (affineOpen param') (affineOpen param) h
      (affineY param' • resDifferential param' le_top (globalForm param' hΔ)) =
    pullDifferential g (legendreMap param') (legendreMap param) (𝟙 _) hb
      (affineOpen param') (affineOpen param) h (dSection param' (affineX param')) at he
  rw [pullDifferential_smul_on_open] at he
  have hd : gΩ (dSection param' (affineX param')) =
      dSection param (g.appLE (affineOpen param') (affineOpen param) h (affineX param')) :=
    IncidenceLegendre.pullDifferential_d g (legendreMap param') (legendreMap param) (𝟙 _)
      hb (affineOpen param') (affineOpen param) h (affineX param')
  have hr' : resDifferential param (le_top : affineOpen param ≤ ⊤)
      (pullGlobalDifferential g (legendreMap param') (legendreMap param) (𝟙 _) hb
        (globalForm param' hΔ)) =
      gΩ (resDifferential param' le_top (globalForm param' hΔ)) := hr
  rw [hr']
  exact seriesCoefficient_pullback s t g G hg h hG _ (he.trans hd)

/-- The formal coefficient of an affine differential after the actual
scheme pullback along a change of coefficients. -/
theorem seriesCoefficient_pullDifferential_map {k : Type u} [CommRing k]
    (red : R →+* k) {param a : R} {param₀ a₀ : k}
    (s : FormalChart param a) (c : FormalChart param₀ a₀)
    (i : E[param₀] ⟶ E[param])
    (φ : IncidenceLegendre.affineRing param ⟶ IncidenceLegendre.affineRing param₀)
    (hi : J[param₀] ≫ i = Spec.map φ ≫ J[param])
    (hb : i ≫ legendreMap param = legendreMap param₀ ≫ Spec.map (CommRingCat.ofHom red))
    (hcoeff : ∀ z : FormalChart.AffineRing param, (s.toPowerSeries z).map red =
      c.toPowerSeries (φ z))
    (h : affineOpen param₀ ≤ i ⁻¹ᵁ affineOpen param) (ω : Γ(Ω (legendreMap param), affineOpen param)) :
    (seriesCoefficient param (formalSeriesHom param s) (formalSeriesHom_constant param s) ω).map red =
      seriesCoefficient param₀ (formalSeriesHom param₀ c) (formalSeriesHom_constant param₀ c)
        (pullDifferential i (legendreMap param) (legendreMap param₀)
          (Spec.map (CommRingCat.ofHom red)) hb (affineOpen param) (affineOpen param₀) h ω) :=
  seriesCoefficient_reduction red (i.appLE (affineOpen param) (affineOpen param₀) h).hom
    (pullDifferential i (legendreMap param) (legendreMap param₀)
      (Spec.map (CommRingCat.ofHom red)) hb (affineOpen param) (affineOpen param₀) h)
    (pullDifferential_smul_on_open _ _ _ _ _ _ _ _)
    (IncidenceLegendre.pullDifferential_d _ _ _ _ _ _ _ _)
    (formalSeriesHom param s) (formalSeriesHom_constant param s)
    (formalSeriesHom param₀ c) (formalSeriesHom_constant param₀ c)
    (formalSeriesHom_map_of_square red s c i φ hi h hcoeff) ω

/-- The pullback of the normalized global differential through a
prospective Frobenius lift cannot admit a divided restriction whose
reduction extends to a global regular differential. -/
theorem false_of_dividedGlobalPullback {k : Type u} [Field k]
    (red : R →+* k) (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) [CharP k p]
    (hr : ExactPrimeReduction red p)
    {param a : k} {paramW aW paramW' aW' : R}
    (hΔ : IsUnit (IncidenceLegendre.curve param).Δ)
    (hΔ' : IsUnit (IncidenceLegendre.curve paramW').Δ)
    (hparam : (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (c : FormalChart param a) (s : FormalChart paramW aW) (t : FormalChart paramW' aW')
    (i : E[param] ⟶ E[paramW])
    (φ : IncidenceLegendre.affineRing paramW ⟶ IncidenceLegendre.affineRing param)
    (hi : J[param] ≫ i = Spec.map φ ≫ J[paramW])
    (hibr : i ≫ legendreMap paramW = legendreMap param ≫ Spec.map (CommRingCat.ofHom red))
    (hcoeff : ∀ z : FormalChart.AffineRing paramW, (s.toPowerSeries z).map red =
      c.toPowerSeries (φ z))
    (h : affineOpen param ≤ i ⁻¹ᵁ affineOpen paramW)
    (g : E[paramW] ⟶ E[paramW'])
    (G : FormalChart.AffineRing paramW' →ₐ[R] FormalChart.AffineRing paramW)
    (hg : J[paramW] ≫ g = Spec.map (CommRingCat.ofHom G.toRingHom) ≫ J[paramW'])
    (hgb : g ≫ legendreMap paramW' = legendreMap paramW ≫ 𝟙 _)
    {u : PowerSeries R} {hu : PowerSeries.HasSubst u}
    (hG : s.toPowerSeries.comp G = (PowerSeries.substAlgHom hu).comp t.toPowerSeries)
    (hup : u.map red = PowerSeries.X ^ p)
    (w : Γ(Ω (legendreMap paramW), affineOpen paramW)) (η : Γ(Ω (legendreMap param), ⊤))
    (hw : p • w = resDifferential paramW (le_top : affineOpen paramW ≤ ⊤)
      (pullGlobalDifferential g (legendreMap paramW') (legendreMap paramW) (𝟙 _) hgb
        (globalForm paramW' hΔ')))
    (hη : pullDifferential i (legendreMap paramW) (legendreMap param)
      (Spec.map (CommRingCat.ofHom red)) hibr (affineOpen paramW) (affineOpen param) h w =
        resDifferential param (le_top : affineOpen param ≤ ⊤) η) :
    False := by
  let β := pullDifferential i (legendreMap paramW) (legendreMap param)
    (Spec.map (CommRingCat.ofHom red)) hibr (affineOpen paramW) (affineOpen param) h
  let ω := resDifferential paramW (le_top : affineOpen paramW ≤ ⊤)
    (pullGlobalDifferential g (legendreMap paramW') (legendreMap paramW) (𝟙 _) hgb
      (globalForm paramW' hΔ'))
  have ht : red (t.differential : PowerSeries R).constantCoeff ≠ 0 :=
    ((t.differential.isUnit.map PowerSeries.constantCoeff).map red).ne_zero
  exact false_of_dividedAffineForm red p hp hp₂ hr hΔ hparam c s _ β
    (pullDifferential_smul_on_open _ _ _ _ _ _ _ _)
    (IncidenceLegendre.pullDifferential_d _ _ _ _ _ _ _ _)
    (formalSeriesHom_map_of_square red s c i φ hi h hcoeff)
    (t.differential : PowerSeries R) u hup ht ω w η
    (seriesCoefficient_pullGlobalForm s t g G hg hgb hΔ' hG) hw hη

#print axioms pullDifferential_restrict_opens
#print axioms seriesCoefficient_pullGlobalForm
#print axioms seriesCoefficient_pullDifferential_map
#print axioms false_of_dividedGlobalPullback

end HartshorneC.DivisorLegendre
