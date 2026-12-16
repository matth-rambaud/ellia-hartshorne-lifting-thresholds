module

public import HartshorneC.DivisorLegendreDifferentialGlobalPullback
public import HartshorneC.IncidenceLegendreDifferentialDivision
public import HartshorneC.DivisorLegendreNonliftFormal

/-! The relative Frobenius of a Legendre curve with vanishing Hasse
coefficient does not lift to its prescribed length-two Witt equations. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open HartshorneC.OddLegendre HartshorneC.IncidenceLegendre
open HartshorneC.OddLegendre.FormalChart (familyMapTo affineMapTo)

namespace HartshorneC.DivisorLegendre

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => wittReduction p k
local notation "b" => wittReductionSpec p k
local notation "E[" z "]" => projOf (IncidenceLegendre.curve z)
local notation "Ω[" z "]" => Scheme.Hom.relativeDifferentials (legendreMap z)

omit [CharP k p] [PerfectRing k p] in
private theorem familyMapTo_self (θ : W₂) :
    familyMapTo red θ rfl = mapFamily red θ := by
  simp only [familyMapTo, eqToHom_refl, Category.id_comp]

omit [CharP k p] [PerfectRing k p] in
private theorem familyMapTo_base (θ : W₂) {param : k} (h : red θ = param) :
    familyMapTo red θ h ≫ legendreMap θ = legendreMap param ≫ b := by
  subst param
  rw [familyMapTo_self]
  exact (isPullback_specialization p k θ).w

private theorem witt_discriminant_isUnit (hp₂ : p ≠ 2) (θ : W₂)
    (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1) : IsUnit (IncidenceLegendre.curve θ).Δ := by
  apply IncidenceLegendre.isUnit_discriminant
  · apply isUnit_of_wittReduction_ne_zero p k
    rw [map_ofNat]
    exact (IncidenceLegendre.isUnit_two p k hp₂).ne_zero
  · exact isUnit_of_wittReduction_ne_zero p k h₀
  · apply isUnit_of_wittReduction_ne_zero p k
    rw [map_sub, map_one]
    exact sub_ne_zero.mpr h₁

omit [PerfectRing k p] in
/-- A relative pullback reducing to Frobenius is zero on differentials
after passage to the special fibre. -/
theorem reduce_pullGlobalDifferential_eq_zero_of_frobenius
    (θ θ' : W₂) (hθ' : red θ' = frobenius k p (red θ))
    (F : E[θ] ⟶ E[θ'])
    (hbase : F ≫ legendreMap θ' = legendreMap θ)
    (hF : familyMapTo red θ rfl ≫ F =
      relativeFrobenius p (red θ) ≫ familyMapTo red θ' hθ')
    (ω' : Γ(Ω[θ'], ⊤)) :
    reduceGlobalDifferential p k θ
      (pullGlobalDifferential F (legendreMap θ') (legendreMap θ) (𝟙 _)
        (hbase.trans (Category.comp_id _).symm) ω') = 0 := by
  let i := mapFamily red θ
  let j := familyMapTo red θ' hθ'
  let q := relativeFrobenius p (red θ)
  let f := legendreMap θ
  let f' := legendreMap θ'
  let f₀ := legendreMap (red θ)
  let f₀' := legendreMap (frobenius k p (red θ))
  have hi : i ≫ f = f₀ ≫ b := (isPullback_specialization p k θ).w
  have hj : j ≫ f' = f₀' ≫ b := familyMapTo_base p k θ' hθ'
  have hq : q ≫ f₀' = f₀ ≫ 𝟙 _ :=
    (relativeFrobenius_projection p (red θ)).trans (Category.comp_id _).symm
  have hFb : F ≫ f' = f ≫ 𝟙 _ := hbase.trans (Category.comp_id _).symm
  have hFL : (i ≫ F) ≫ f' = f₀ ≫ (b ≫ 𝟙 _) := by
    rw [Category.assoc, hFb, ← Category.assoc, hi, Category.assoc]
  have hFR : (q ≫ j) ≫ f' = f₀ ≫ ((𝟙 _) ≫ b) := by
    rw [Category.assoc, hj, ← Category.assoc, hq, Category.assoc]
  have hsq : i ≫ F = q ≫ j := by
    rw [familyMapTo_self p k θ] at hF
    exact hF
  change pullGlobalDifferential i f f₀ b hi (pullGlobalDifferential F f' f (𝟙 _) hFb ω') = 0
  calc
    _ = pullGlobalDifferential (i ≫ F) f' f₀ (b ≫ 𝟙 _) hFL ω' :=
      pullGlobalDifferential_comp F i f' f f₀ (𝟙 _) b hFb hi hFL ω'
    _ = pullGlobalDifferential (q ≫ j) f' f₀ ((𝟙 _) ≫ b) hFR ω' :=
      DFunLike.congr_fun (pullGlobalDifferential_congr hsq f' f₀ _ _ hFL hFR) ω'
    _ = pullGlobalDifferential q f₀' f₀ (𝟙 _) hq
        (pullGlobalDifferential j f' f₀' b hj ω') :=
      (pullGlobalDifferential_comp j q f' f₀' f₀ b (𝟙 _) hj hq hFR ω').symm
    _ = 0 := pullGlobalDifferential_legendre_frobenius_eq_zero p (red θ) _

omit [CharP k p] [PerfectRing k p] in
/-- The projective Witt reduction preserves the standard affine open. -/
theorem specialization_preimage_affine (θ : W₂) :
    mapFamily red θ ⁻¹ᵁ affineOpen θ = affineOpen (red θ) := by
  unfold affineOpen
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.image_top_eq_opensRange]
  exact mapFamily_preimage_affineChart red θ

private theorem local_divided_restriction
    (θ : W₂) [Smooth (legendreMap θ)] [IsSeparated (legendreMap θ)]
    (ω : Γ(Ω[θ], ⊤)) (hω : reduceGlobalDifferential p k θ ω = 0) :
    ∃ (w : Γ(Ω[θ], affineOpen θ)) (η : Γ(Ω[red θ], ⊤)),
      p • w = resDifferential θ (le_top : affineOpen θ ≤ ⊤) ω ∧
      pullDifferential (mapFamily red θ) (legendreMap θ) (legendreMap (red θ)) b
        (isPullback_specialization p k θ).w (affineOpen θ) (affineOpen (red θ))
        (specialization_preimage_affine p k θ).ge w =
          resDifferential (red θ) (le_top : affineOpen (red θ) ≤ ⊤) η := by
  let : Smooth (IncidenceLegendre.family θ).map := inferInstanceAs (Smooth (legendreMap θ))
  let : IsSeparated (IncidenceLegendre.family θ).map := inferInstanceAs (IsSeparated (legendreMap θ))
  let i := mapFamily red θ
  let U := affineOpen θ
  let U₀ := affineOpen (red θ)
  have he : i ⁻¹ᵁ U = U₀ := specialization_preimage_affine p k θ
  have ha := affineOpen_isAffineOpen θ
  obtain ⟨w, hw⟩ := exists_affine_divide_global_witt p k θ ω hω U ha
  obtain ⟨η, hη, -⟩ := existsUnique_divide_global_witt p k θ ω hω
  refine ⟨w, η, hw, ?_⟩
  have hr := congrArg (resDifferential (red θ) he.ge) (hη U ha w hw)
  have hcomp := resDifferential_comp (red θ) he.ge (le_top : i ⁻¹ᵁ U ≤ ⊤) η
  have hid : (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  have hi : (Ω[θ]).presheaf.map (homOfLE (le_rfl : U ≤ U)).op = 𝟙 _ :=
    (congrArg (Ω[θ]).presheaf.map hid).trans ((Ω[θ]).presheaf.map_id _)
  have hpull := pullDifferential_restrict_opens i (legendreMap θ) (legendreMap (red θ)) b
    (isPullback_specialization p k θ).w (le_rfl : U ≤ U) he.ge le_rfl he.ge w
  rw [hi, ConcreteCategory.id_apply] at hpull
  exact hpull.symm.trans (hr.symm.trans hcomp)

/-- The actual relative Frobenius does not lift between the specified
length-two Witt lifts of a Legendre curve with vanishing Hasse coefficient. -/
theorem relativeFrobenius_nonlift_witt [IsAlgClosed k]
    (hp₂ : p ≠ 2) (θ θ' : W₂) (hθ' : red θ' = frobenius k p (red θ))
    (h₀ : red θ ≠ 0) (h₁ : red θ ≠ 1)
    (hH : (cubic (red θ) ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (F : E[θ] ⟶ E[θ']) (hbase : F ≫ legendreMap θ' = legendreMap θ)
    (hF : mapFamily red θ ≫ F =
      relativeFrobenius p (red θ) ≫ familyMapTo red θ' hθ') :
    False := by
  let param := red θ
  have hp : p.Prime := Fact.out
  have h₀' : red θ' ≠ 0 := by
    rw [hθ']
    exact pow_ne_zero p h₀
  have h₁' : red θ' ≠ 1 := by
    intro hz
    apply h₁
    exact (frobenius k p).injective ((hθ'.symm.trans hz).trans (map_one _).symm)
  have hΔ : IsUnit (IncidenceLegendre.curve param).Δ := IncidenceLegendre.isUnit_discriminant param
    (IncidenceLegendre.isUnit_two p k hp₂) (isUnit_iff_ne_zero.mpr h₀)
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h₁))
  have hΔW := witt_discriminant_isUnit p k hp₂ θ h₀ h₁
  have hΔW' := witt_discriminant_isUnit p k hp₂ θ' h₀' h₁'
  let : SmoothOfRelativeDimension 1 (legendreMap θ) := smoothOfRelativeDimension_projectionOf _ hΔW
  let : Smooth (legendreMap θ) := SmoothOfRelativeDimension.smooth 1 _
  let : IsProper (legendreMap θ) := isProper_projectionOf _
  let hFb : F ≫ legendreMap θ' = legendreMap θ ≫ 𝟙 _ :=
    hbase.trans (Category.comp_id _).symm
  have hF' : familyMapTo red θ rfl ≫ F =
      relativeFrobenius p param ≫ familyMapTo red θ' hθ' := by
    rw [familyMapTo_self]
    exact hF
  let ω' := globalForm θ' hΔW'
  let ω := pullGlobalDifferential F (legendreMap θ') (legendreMap θ) (𝟙 _) hFb ω'
  have hω : reduceGlobalDifferential p k θ ω = 0 :=
    reduce_pullGlobalDifferential_eq_zero_of_frobenius p k θ θ' hθ' F hbase hF' ω'
  obtain ⟨w, η, hw, hη⟩ := local_divided_restriction p k θ ω hω
  let hr := exactPrimeReduction_witt p k
  let hsurj := wittReduction_surjective p k
  obtain ⟨a, ⟨c⟩⟩ := FormalChart.exists_chart p hp₂ param
  obtain ⟨aW, haW⟩ := hsurj a
  obtain ⟨aW', haW'⟩ := hsurj (frobenius k p a)
  obtain ⟨s, hs⟩ := FormalChart.exists_lift hr hsurj hp₂ (rfl : red θ = param) haW c
  obtain ⟨t, ht⟩ := FormalChart.exists_lift hr hsurj hp₂ hθ' haW' (c.map (frobenius k p))
  let φ := affineMapTo red θ (rfl : red θ = param)
  obtain ⟨G, hG, hu, hsub, hsubst⟩ :=
    FormalChart.schemeFrobeniusLift_subst p hr hsurj hp₂ c s t
      (rfl : red θ = param) hθ' haW haW' hs ht F hbase hF'
  have hi : chartZ (IncidenceLegendre.curve param) ≫ mapFamily red θ =
      Spec.map φ ≫ chartZ (IncidenceLegendre.curve θ) := by
    have hc := FormalChart.affineChart_familyMapTo red θ (rfl : red θ = param)
    rw [familyMapTo_self] at hc
    exact hc
  exact false_of_dividedGlobalPullback red p hp hp₂ hr hΔ hΔW' hH c s t
    (mapFamily red θ) φ hi (isPullback_specialization p k θ).w
    (FormalChart.affineMapTo_chart red (rfl : red θ = param) haW s c hs)
    (specialization_preimage_affine p k θ).ge
    F G hG.symm hFb hsubst hu w η hw hη

omit [PerfectRing k p] in
/-- At every odd prime, some smooth Legendre cubic has relative Frobenius
which fails to lift between every pair of its Witt lifts given by the
Legendre equations. -/
theorem exists_legendre_relativeFrobenius_nonlift_witt [IsAlgClosed k] (hp₂ : p ≠ 2) :
    ∃ param : k, param ≠ 0 ∧ param ≠ 1 ∧
      (cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0 ∧
      ∀ (θ θ' : W₂) (hθ : red θ = param) (hθ' : red θ' = frobenius k p param),
        ¬ ∃ F : E[θ] ⟶ E[θ'], F ≫ legendreMap θ' = legendreMap θ ∧
          familyMapTo red θ hθ ≫ F = relativeFrobenius p param ≫ familyMapTo red θ' hθ' := by
  let : ExpChar k p := .prime Fact.out
  let : PerfectRing k p := inferInstance
  obtain ⟨param, hparam₀, hparam₁, hH⟩ := exists_coeff_cubic_pow_eq_zero (k := k) p Fact.out hp₂
  refine ⟨param, hparam₀, hparam₁, hH, ?_⟩
  intro θ θ' hθ hθ' h
  subst param
  obtain ⟨F, hbase, hF⟩ := h
  rw [familyMapTo_self] at hF
  exact relativeFrobenius_nonlift_witt p k hp₂ θ θ' hθ' hparam₀ hparam₁ hH F hbase hF

#print axioms relativeFrobenius_nonlift_witt
#print axioms exists_legendre_relativeFrobenius_nonlift_witt

end HartshorneC.DivisorLegendre
