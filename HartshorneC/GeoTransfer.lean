module
public import HartshorneC.GeoRecover
public import HartshorneC.DivisorGeoLifting

/-! Transfer an embedded lift from the high Cartier twist to the original curve. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit
open AlgebraicGeometry.ProjectiveSpectrum.Proj
namespace HartshorneC.Geo
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem transfer_trunc {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]
    {π : R} (hi : Irreducible π) {n : ℕ} (hn : 0 < n) (red : R →+* k)
    (hs : Function.Surjective red) (hπ : red π = 0)
    {d : ℕ} (a : grading k d) (ha₀ : (a : Poly k) ≠ 0)
    {Y : Scheme} (t : Y ⟶ projectiveHypersurface a) [IsClosedImmersion t]
    [IsEffectiveCartierDivisor t.ker]
    (hv : Subsingleton (Ext.{0} (projectiveHypersurface a).unitModule (invertibleSheaf t.ker) 1))
    (C : (projectiveHypersurface a).IdealSheafData) [IsEffectiveCartierDivisor C]
    (m : ℤ) (e : twistedCartierSheaf (projectiveHypersurfaceι a) C m ≅ invertibleSheaf t.ker)
    (hres : Function.Surjective (pullbackGlobalSections (C.subschemeι ≫ projectiveHypersurfaceι a)
      (twistingSheaf (grading k) (d : ℤ))))
    (hLift : HasFlatEmbeddedLift ((C.subschemeι ≫ projectiveHypersurfaceι a) ≫
      (projectiveModelIso (.of k)).inv) (CommRingCat.ofHom (truncRed red hπ hn))) :
    HasFlatEmbeddedLift ((t ≫ projectiveHypersurfaceι a) ≫
      (projectiveModelIso (.of k)).inv) (CommRingCat.ofHom (truncRed red hπ hn)) := by
  let A := CommRingCat.of (Trunc π n)
  let i₀ := C.subschemeι ≫ projectiveHypersurfaceι a
  have ha : (a : Poly k) ∈ idealOfClosedSubscheme (grading k) i₀ :=
    (mem_projectiveIdeal_iff_restriction_eq_zero i₀ a).mpr
      ((evalForm_eq_zero_iff_factors_through_hypersurface a i₀).mpr ⟨C.subschemeι, rfl⟩)
  obtain ⟨X, j, u, hj, hjflat, hcart⟩ := hLift
  let j' := j ≫ (projectiveModelIso A).hom
  have : IsClosedImmersion j' := by unfold j'; infer_instance
  have : Flat (j' ≫ projModelToSpec A 3) := by
    dsimp only [j']
    rw [Category.assoc, projectiveModelIso_hom_structure]
    exact hjflat
  have hc : IsPullback u i₀ j' (modRed (truncRed red hπ hn)) := by
    have h := polynomial_cartesian hcart
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  obtain ⟨b, hb', hba⟩ := lift_homogeneous_equation_of_restriction_surjective
    π hi.ne_zero _ hn (truncRed red hπ hn) (truncRed_surjective hs hπ hn)
    (truncRed_ker hs hi hπ hn) j' i₀ u hc hres _ ha
  have : Flat (surfaceMap b) := flat_projectiveHypersurface_of_nonzero_reduction hi hn hs hπ b (by
    change (GradedRingHom.gradedAddHom (polyRed (truncRed red hπ hn)) d b : Poly k) ≠ 0
    rw [hba]
    exact ha₀)
  obtain ⟨P⟩ := pairOnSurface_of_eq _ _ _ _ hc a b ha hb' hba
  have eq : P.special = C.subschemeι := (cancel_mono (projectiveHypersurfaceι a)).mp P.special_eq
  have he : P.special.ker = C := by rw [eq, Scheme.IdealSheafData.ker_subschemeι]
  obtain ⟨L,hL,⟨eL⟩⟩ := P.exists_invertible_lift_of_twistedCartierIso hi hn hs hπ
    (by rw [he]; infer_instance) m (invertibleSheaf t.ker) (by rw [he]; exact e)
  have : LocallyOfFiniteType (surfaceMap b) := by unfold surfaceMap; infer_instance
  have : LocallyOfFinitePresentation (surfaceMap b) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨D,hD,_,hf⟩ := exists_relativeCartier_of_trunc_fibre π hi.ne_zero n hn
    (truncRed red hπ hn) (truncRed_surjective hs hπ hn) (truncRed_ker hs hi hπ hn)
    P.surface_cart L t.ker eL hv
  exact recover_embedding _ P.surface_cart P.ambient_comm t D hD

#print axioms transfer_trunc
end HartshorneC.Geo
