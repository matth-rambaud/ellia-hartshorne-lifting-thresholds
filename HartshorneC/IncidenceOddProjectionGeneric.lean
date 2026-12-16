module

public import HartshorneC.IncidenceOddProjectionPencil
public import HartshorneC.DivisorOddDerivativeRankConstraints

/-! A four-section projection with simultaneous control on the two charts. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.InvertibleStalk Stacks.Bertini
open Stacks.ImmersionEvaluationSurjective
open HartshorneC.OddSplit

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Choose the two remaining coordinates for a smooth transverse pencil.
The resulting projection is unramified at the prescribed point and at
every exceptional point of the pencil in the first chart. -/
theorem exists_projection_sections_for_pencil
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsIntegral X] [NoetherianSpace X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f]
    {L : X.Modules} [IsInvertibleModule X L] [L.IsCoherent]
    (hL : Scheme.Modules.IsAmple X L)
    (s₀ s₁ : Γ(L, ⊤)) (x₀ : X) (hx₀ : IsClosed ({x₀} : Set X))
    (h₀ : x₀ ∈ nvOpen L s₀) (h₁ : x₀ ∉ nvOpen L s₁)
    (hgen : ∀ x : X, ∃ t : Γ(L, ⊤), x ∈ nvOpen L t)
    [SmoothOfRelativeDimension 1 ((zeroScheme X L s₀).subschemeι ≫ f)]
    [SmoothOfRelativeDimension 1 ((zeroScheme X L s₁).subschemeι ≫ f)]
    (hcut : let C := zeroScheme X L s₀
            let D := zeroScheme X L s₁
            SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f))
    (hjet₀ : Function.Surjective ((completeSectionFamily f L).evalVector x₀))
    (hfixed : sectionCotangentCoordinates f hx₀ h₀ s₁ ≠ 0)
    (hjets : ∀ (x : X), IsClosed ({x} : Set X) → x₀ ≠ x →
      ∀ (t : Γ(L, ⊤)) (ht : x ∈ nonvanishingLocus L t) (w : X.presheaf.stalk x),
        ∃ s : Γ(L, ⊤), x₀ ∉ nonvanishingLocus L s ∧
          stalkCoord L ht s - w ∈ maximalIdeal (X.presheaf.stalk x) ^ 3)
    (h₂ : IsUnit (2 : k)) :
    ∃ (Z : Set X) (U : X.Opens) (hU : U ≤ nvOpen L s₀),
      let g := pencil f s₀ s₁ U hU
      let p := line (Spec (.of k)) ↘ Spec (.of k)
      let hgp : U.ι ≫ f = g ≫ p := (lineMap_over (U.ι ≫ f) _).symm
      ∃ (hsm : SmoothOfRelativeDimension 1 g)
        (v w : (pointVanishingProjectionFamily f L x₀).V),
      let σ : Fin 4 → Γ(L, ⊤) := Fin.cons s₀ ![s₁, v.val, w.val]
      let T := nvOpen L s₁
      let J := (zeroScheme X L s₀).comap T.ι
      let j := J.subschemeι
      let θ := pointVanishingProjectionChartFunctions f L x₀ s₁ T le_rfl
      let q := T.ι ≫ f
      let θY := Category.comp_id (j ≫ q) ▸ (appTopFunctionsLinear j q).comp θ
      ∃ hsmY : SmoothOfRelativeDimension 1 (j ≫ q),
      let F := relativeDerivativeFamily (j ≫ q) (𝟙 _) θY
      let ψ := hgp ▸ pointVanishingProjectionChartFunctions f L x₀ s₀ U hU
      let G := relativeDerivativeFamily g p ψ
      let C := G.divisor v
      let E := (G.divisor w).comap C.subschemeι
      ∃ hσ : GeneratesStalks σ,
        let φ := projectionOfSections f σ hσ
        Z.Finite ∧ (U : Set X) = (nvOpen L s₀ : Set X) \ (Z ∪ {x₀}) ∧
        IsFinite φ ∧ (φ.base ⁻¹' {φ x₀} = {x₀}) ∧
        UnramifiedAt φ x₀ ∧ (∀ z ∈ Z, UnramifiedAt φ z) ∧
        (∀ b ∈ (zeroScheme X L s₀ ⊔ zeroScheme X L s₁).support,
          b ∈ nonvanishingLocus L v.val) ∧
        (∀ y : J.subscheme, y ∈ nonvanishingLocus F.L (F.sectionOf v) ∨
          y ∈ nonvanishingLocus F.L (F.sectionOf w)) ∧
        SmoothOfRelativeDimension 1 (C.subschemeι ≫ g ≫ p) ∧
        SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ g ≫ p) := by
  obtain ⟨Z, U, hU, hZ, hc, hZ₀, hr, hsm, u, hu⟩ :=
    exists_projection_pencil_open f ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr hL)
      s₀ s₁ x₀ hx₀ h₀ hgen hcut
  let D := pointVanishingProjectionFamily f L x₀
  let T := nvOpen L s₁
  let J := (zeroScheme X L s₀).comap T.ι
  let j := J.subschemeι
  let q := T.ι ≫ f
  let g := pencil f s₀ s₁ U hU
  let p := line (Spec (.of k)) ↘ Spec (.of k)
  let : SmoothOfRelativeDimension 1 g := hsm
  let : SmoothOfRelativeDimension 1 (j ≫ q) := projection_boundary_curve_smooth f _ T
  have hgp : U.ι ≫ f = g ≫ p := (lineMap_over (U.ι ≫ f) _).symm
  let : SmoothOfRelativeDimension 2 (g ≫ p) := by
    rw [← hgp]
    exact SmoothOfRelativeDimension.etale_comp 2 _ _
  let : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  let : QuasiCompact (g ≫ p) := quasiCompact_of_compactSpace _
  let : NoetherianSpace J.subscheme :=
    (j ≫ T.ι).isEmbedding.isInducing.noetherianSpace
  have dimCurve {Y : Scheme} (q : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q] :
      topologicalKrullDim Y ≤ 1 := by
    rw [topologicalKrullDim_eq_iSup_localKrullDim]
    exact iSup_le fun y => by
      rw [← topologicalKrullDimAt_eq_localKrullDim, smooth_local_dimension 1 q y]
      exact le_rfl
  let B : Set X := (zeroScheme X L s₀ ⊔ zeroScheme X L s₁).support
  let : Finite B := (projection_base_points_finite f _ _ hcut).to_subtype
  have hb (b : B) : b.val ≠ x₀ := by
    rintro rfl
    have hz : b.val ∈ (zeroScheme X L s₀).supportSet := by
      have hh := b.property
      change b.val ∈ (zeroScheme X L s₀ ⊔ zeroScheme X L s₁).support at hh
      rw [Scheme.IdealSheafData.support_sup] at hh
      exact hh.1
    exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s₀ b.val).mp h₀ hz
  let I := Z \ ({x₀} : Set X)
  let : Finite I := (hZ.sdiff).to_subtype
  let hci (i : I) := hc i.val i.property.1
  let hti (i : I) := hZ₀ i.property.1
  let : Algebra k (X.presheaf.stalk x₀) := (baseGerm f x₀).toAlgebra
  let : ∀ i : I, Algebra k (X.presheaf.stalk i.val) := fun i => (baseGerm f i.val).toAlgebra
  let K (i : I) := ResidueField (X.presheaf.stalk i.val)
  let : ∀ i, Field (K i) := fun _ => inferInstanceAs (Field (ResidueField _))
  let : ∀ i, Algebra k (K i) := fun _ => inferInstanceAs (Algebra k (ResidueField _))
  let e (i : I) : D.V →ₗ[k] (Fin 2 → K i) :=
    (sectionCotangentCoordinates f (hci i) (hti i)).comp D.ψ
  let e₀ := (sectionCotangentCoordinates f hx₀ h₀).comp D.ψ
  let b := sectionCotangentCoordinates f hx₀ h₀ s₁
  obtain ⟨ℓ, hℓ, hdet⟩ := exists_rankTwo_avoidance_constraint_fixed e₀
    (pointVanishingProjectionFamily_cotangent_at_point f hx₀ h₀ hjet₀) b hfixed
  have hx₀U : x₀ ∉ U := by
    change x₀ ∉ (U : Set X)
    rw [hr]
    exact fun h => h.2 (Or.inr rfl)
  obtain ⟨v, w, hσ, hfib, hbase, hrank, hℓv, hdY, hC, hE⟩ :=
    exists_projection_sections_of_point_jets f L x₀ hx₀ s₀ s₁ h₀ h₁ (fun x _ => hgen x)
      hjets (dimCurve ((zeroScheme X L s₁).subschemeι ≫ f))
      (fun x : B => x.val) hb K e
      (fun i => pointVanishingProjectionFamily_cotangent_off_point f x₀
        (hci i) (hti i) (hjets i.val (hci i) (Ne.symm i.property.2) s₀ (hti i)))
      ℓ hℓ j (dimCurve (j ≫ q)) U hU hx₀U g p hgp h₂ u hu
  let σ : Fin 4 → Γ(L, ⊤) := Fin.cons s₀ ![s₁, v.val, w.val]
  let φ := projectionOfSections f σ hσ
  let hfin : IsFinite φ := isFinite_projectionOfSections f hL σ hσ
  have hxun : UnramifiedAt φ x₀ :=
    unramifiedAt_projectionOfSections_of_sectionCotangent_det
      f σ hσ x₀ hx₀ 0 h₀ ⟨1, by decide⟩ ⟨2, by decide⟩ (hdet v hℓv)
  have hzun (z : X) (hz : z ∈ Z) : UnramifiedAt φ z := by
    by_cases h : z = x₀
    · exact h ▸ hxun
    · let i : I := ⟨z, hz, h⟩
      exact unramifiedAt_projectionOfSections_of_sectionCotangent_det
        f σ hσ z (hci i) 0 (hti i) ⟨2, by decide⟩ ⟨3, by decide⟩ (hrank i)
  exact ⟨Z, U, hU, hsm, v, w, inferInstance, hσ, hZ, hr, hfin, hfib, hxun, hzun,
    fun z hz => hbase ⟨z, hz⟩, hdY, hC, hE⟩

#print axioms exists_projection_sections_for_pencil

end HartshorneC
