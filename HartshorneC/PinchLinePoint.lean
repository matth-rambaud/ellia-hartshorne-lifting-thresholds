module

public import HartshorneC.PinchLineChart
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a point over a local ring, one standard chart contains the entire
image of the point. -/
theorem exists_coordinateOpen_of_localPoint {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing S] (g : Spec (.of S) ⟶ AlgebraicGeometry.Proj (grading R)) :
    ∃ j : Fin 4, (⊤ : (Spec (.of S)).Opens) ≤ g ⁻¹ᵁ coordinateOpen R j := by
  let x : Spec (.of S) := IsLocalRing.closedPoint S
  have hx : g x ∈ ⨆ j : Fin 4, coordinateOpen R j := by
    rw [Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top R 3]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  have hpre : IsLocalRing.closedPoint S ∈ g ⁻¹ᵁ coordinateOpen R j := hj
  exact ⟨j, ((IsLocalRing.closedPoint_mem_iff _).mp hpre).ge⟩

/-- A point of projective three-space over a local algebra has
a representative with one coordinate equal to one. The same vector
annihilates every homogeneous equation of every closed subscheme through
which the point factors. -/
theorem exists_normalized_coords_of_localPoint {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) (g : Spec (.of S) ⟶ AlgebraicGeometry.Proj (grading R))
    (hg : g ≫ projModelToSpec R 3 = Spec.map (CommRingCat.ofHom f)) :
    ∃ (j : Fin 4) (v : Fin 4 → S), v j = 1 ∧
      ∀ {X : Scheme} (i : X ⟶ AlgebraicGeometry.Proj (grading R)) [IsClosedImmersion i]
        (u : Spec (.of S) ⟶ X), u ≫ i = g →
          ∀ {d : ℕ} (q : grading R d), (q : Poly R) ∈ idealOfClosedSubscheme (grading R) i →
            MvPolynomial.eval₂ f v (q : Poly R) = 0 := by
  obtain ⟨j, hj⟩ := exists_coordinateOpen_of_localPoint g
  let U := coordinateOpen R j
  let e := (Scheme.ΓSpecIso (CommRingCat.of S)).hom
  let θ := e.hom.comp (g.appLE U ⊤ hj).hom
  let h := θ.comp (sectionsChartEquiv R j).toRingHom
  have hcoeff : h.comp C = f := by
    ext a
    change e ((g.appLE U ⊤ hj).hom (sectionsChartEquiv R j (C a))) = f a
    rw [coordinateOpen_coeff]
    have hcomp : (projModelToSpec R 3).appLE ⊤ U le_top ≫ g.appLE U ⊤ hj =
        (g ≫ projModelToSpec R 3).appTop :=
      (Scheme.Hom.appLE_comp_appLE g (projModelToSpec R 3) ⊤ U ⊤ le_top hj).trans
        (g ≫ projModelToSpec R 3).appLE_eq_app
    have ha := congrArg (fun p : Γ(Spec (.of R), ⊤) ⟶ Γ(Spec (.of S), ⊤) =>
      p ((Scheme.ΓSpecIso (.of R)).inv a)) hcomp
    change (g.appLE U ⊤ hj).hom
      (((projModelToSpec R 3).appLE ⊤ U le_top).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom a)) = _ at ha
    rw [ha, hg]
    have he := congrArg (fun p : Γ(Spec (.of R), ⊤) ⟶ CommRingCat.of S =>
      p ((Scheme.ΓSpecIso (.of R)).inv a)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))
    let eR := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    change e ((Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv a)) =
      f (eR (eR.symm a)) at he
    exact he.trans (congrArg f (eR.apply_symm_apply a))
  refine ⟨j, chartCoords j h, chartCoords_pivot j h, ?_⟩
  intro X i _ u hu d q hq
  have huU : (⊤ : (Spec (.of S)).Opens) ≤ u ⁻¹ᵁ (i ⁻¹ᵁ U) := by
    change (⊤ : (Spec (.of S)).Opens) ≤ (u ≫ i) ⁻¹ᵁ U
    rwa [hu]
  let η := e.hom.comp (u.appLE (i ⁻¹ᵁ U) ⊤ huU).hom
  have hcomp : i.app U ≫ u.appLE (i ⁻¹ᵁ U) ⊤ huU = g.appLE U ⊤ hj := by
    rw [← i.appLE_eq_app, Scheme.Hom.appLE_comp_appLE]
    subst g
    rfl
  have hθ : θ = η.comp (i.app U).hom := by
    exact (congrArg (fun p : Γ(AlgebraicGeometry.Proj (grading R), U) ⟶ Γ(Spec (.of S), ⊤) =>
      e.hom.comp p.hom) hcomp).symm
  have hzero := eval₂_chartCoords_eq_zero_of_factors i j θ η hθ q hq
  change MvPolynomial.eval₂ (h.comp C) (chartCoords j h) (q : Poly R) = 0 at hzero
  rwa [hcoeff] at hzero

end HartshorneC
