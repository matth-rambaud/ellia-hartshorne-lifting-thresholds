module

public import HartshorneC.IncidenceGeoConormal
public import HartshorneC.IncidenceGeoJets
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsLocallyFree
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineLocalFree
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Module
public import StacksFrontier.RingTheory.Module.LocallyFree.Field

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct KaehlerDifferential MvPolynomial
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

private def chartBaseEquiv {Λ R B : Type} [CommRing Λ] [CommRing R] [CommRing B]
    [Algebra Λ B] [Algebra R B] (b : Λ ≃+* R)
    (h : ∀ l, algebraMap Λ B l = algebraMap R B (b l)) : Ω[B⁄Λ] ≃ₗ[B] Ω[B⁄R] :=
  let : Algebra Λ R := b.toRingHom.toAlgebra
  have : IsScalarTower Λ R B := .of_algebraMap_eq h
  let : Algebra R Λ := b.symm.toRingHom.toAlgebra
  have : IsScalarTower R Λ B := .of_algebraMap_eq fun r => by
    change algebraMap R B r = algebraMap Λ B (b.symm r)
    rw [h, RingEquiv.apply_symm_apply]
  LinearEquiv.ofLinearMap (KaehlerDifferential.map Λ R B B) (KaehlerDifferential.map R Λ B B)
    (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun x => by simp))
    (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun x => by simp))

private theorem chart_relativeDifferentials_rank_one {X S : Scheme} (f : X ⟶ S)
    [SmoothOfRelativeDimension 1 f] :
    Scheme.Modules.IsFiniteLocallyFreeOfRank (Scheme.Hom.relativeDifferentials f) 1 := by
  intro x
  obtain ⟨V, hV, U, hU, hxU, hUV, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  obtain ⟨ρ, _, hcard, ⟨e⟩⟩ := exists_restrict_relativeDifferentials_iso_free f hU hV hUV hstd
  exact ⟨U, hxU, ⟨e ≪≫ (SheafOfModules.freeFunctor (R := (U : Scheme).ringCatSheaf)).mapIso
    ((Finite.equivFinOfCardEq hcard).trans Equiv.ulift.symm).toIso⟩⟩

set_option maxHeartbeats 800000 in
/-- The differentials on an affine chart of a smooth space curve are finite
locally free of rank one over the chart coordinate ring. -/
theorem incidenceGeo_chartCotangentRank {k K : Type} [Field k] [Field K]
    {C : Scheme} (i : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3)] (j : Fin 4)
    (point : Γ(C, subschemeChart i j) →+* K) :
    let B := Γ(C, subschemeChart i j)
    let : Algebra B K := point.toAlgebra
    let : Algebra k B := ((chartPresentation i j).comp MvPolynomial.C).toAlgebra
    Module.finrank K (K ⊗[B] Ω[B⁄k]) = 1 := by
  let U := subschemeChart i j
  let hU : IsAffineOpen U := isAffineOpen_subschemeChart i j
  let B := Γ(C, U)
  let : Algebra B K := point.toAlgebra
  let : Algebra k B := ((chartPresentation i j).comp MvPolynomial.C).toAlgebra
  let S := Spec (.of k)
  let V : S.Opens := ⊤
  let f := i ≫ projModelToSpec k 3
  let hUV : U ≤ f ⁻¹ᵁ V := le_top
  let Λ := Γ(S, V)
  let : Algebra Λ B := (f.appLE V U hUV).hom.toAlgebra
  let b : k ≃+* Λ := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have hb (r : k) : algebraMap k B r = algebraMap Λ B (b r) := by
    change chartPresentation i j (MvPolynomial.C r) = _
    rw [chartPresentation_C, projToSpecCoeff_eq_projModelToSpec]
    rfl
  let F := Scheme.Hom.relativeDifferentials f
  have : F.IsQuasicoherent := Scheme.Hom.isQuasicoherent_relativeDifferentials f
  have hr : Scheme.Modules.IsFiniteLocallyFreeOfRank F 1 :=
    chart_relativeDifferentials_rank_one f
  have hres : Scheme.Modules.IsFiniteLocallyFreeOfRank (F.restrict hU.fromSpec) 1 :=
    hr.restrict hU.fromSpec
  have htilde := Stacks.Modules.isFiniteLocallyFreeOfRank_of_iso
    (Stacks.Modules.tildeIsoRestrictFromSpec F hU).symm 1 hres
  have hsections : Module.IsFiniteLocallyFreeOfRank B Γ(F, U) 1 :=
    (tilde_isFiniteLocallyFreeOfRank_iff B Γ(F, U) 1).mp htilde
  let eAff := (Stacks.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso
    f hU hUV (isAffineOpen_top S)).choose
  let e₀ : Γ(F, U) ≃ₗ[B] Ω[B⁄Λ] :=
    LinearEquiv.ofBijective (eAff.hom.hom : Γ(F, U) →ₗ[B] Ω[B⁄Λ])
      (ConcreteCategory.bijective_of_isIso eAff.hom)
  let e : Γ(F, U) ≃ₗ[B] Ω[B⁄k] := e₀.trans (chartBaseEquiv b hb).symm
  have hfree := Module.IsFiniteLocallyFreeOfRank.of_linearEquiv e hsections
  have : Module.Finite B Ω[B⁄k] := by
    obtain ⟨ι, t, ht, hbasis⟩ := hfree
    refine Module.Finite.of_localizationSpan (Set.range t) ht ?_
    rintro ⟨g, ⟨a, rfl⟩⟩
    exact Module.Finite.of_basis (hbasis a).some
  exact (Module.IsFiniteLocallyFreeOfRank.finite_and_finrank_eq (hfree.baseChange K)).2


open AlgebraicGeometry.ProjectiveSpectrum.Proj

set_option maxHeartbeats 800000 in
/-- At every chart point of a smooth space curve, equations in the projective
ideal of each sufficiently large degree supply two independent gradients. -/
theorem incidenceGeo_smoothCurveDirections {k K : Type} [Field k] [Field K]
    {C : Scheme} (i : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ projModelToSpec k 3)] (j : Fin 4)
    (point : Γ(C, subschemeChart i j) →+* K) :
    let τ := chartPresentation i j
    let f := point.comp (τ.comp MvPolynomial.C)
    let v := j.insertNth 1 (fun l => point (τ (X l)))
    ∃ B : ℕ, ∀ D ≥ B, ∃ G : Fin 2 → grading k D,
      (∀ a, (G a : Poly k) ∈ idealOfClosedSubscheme (grading k) i) ∧
      LinearIndependent K (fun a l => eval₂ f v (pderiv l (G a : Poly k))) := by
  let τ := chartPresentation i j
  let f := point.comp (τ.comp MvPolynomial.C)
  let v : Fin 4 → K := j.insertNth 1 (fun l => point (τ (X l)))
  let I := idealOfClosedSubscheme (grading k) i
  obtain ⟨d, F, hF, hzero, hli⟩ :=
    incidenceGeo_twoProjectiveDirections i j point (incidenceGeo_chartCotangentRank i j point).le
  refine ⟨Finset.univ.sup d, fun D hD => ?_⟩
  have hd (a : Fin 2) : d a ≤ D := (Finset.le_sup (Finset.mem_univ a)).trans hD
  have hv : v j ≠ 0 := by simp [v]
  have hHom (a : Fin 2) : (F a : Poly k).IsHomogeneous (d a) := by
    simpa using F a |>.property
  have hG (a : Fin 2) := incidenceGeo_raiseDegree f I (hF a) (hHom a) (hd a) v (hzero a) j hv
  choose G hGI hGD c hc hder using hG
  refine ⟨fun a => ⟨G a, hGD a⟩, hGI, ?_⟩
  have h := hli.units_smul (fun a => Units.mk0 (c a) (hc a))
  have he : (fun a l => eval₂ f v (pderiv l (G a))) =
      fun a => Units.mk0 (c a) (hc a) • (fun l => eval₂ f v (pderiv l (F a : Poly k))) := by
    funext a l
    exact hder a l
  exact he.symm ▸ h

end HartshorneC
