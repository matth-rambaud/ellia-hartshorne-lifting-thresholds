module

public import HartshorneC.IncidenceLegendreWitt

/-!
# Products of Legendre curves and their Witt lifts

The fibre product of two pointed Legendre families is smooth of relative
dimension two and proper when both families are elliptic. The product
commutes with coefficient change, in particular with Witt reduction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.IncidenceLegendre

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The product of two Legendre curves over the common coefficient ring. -/
abbrev product (param param' : R) : Scheme.{u} :=
  pullback (family param).map (family param').map

/-- The structure morphism of the product of two Legendre curves. -/
abbrev productProjection (param param' : R) : product param param' ⟶ Spec (CommRingCat.of R) :=
  pullback.fst (family param).map (family param').map ≫ (family param).map

theorem productProjection_eq_snd (param param' : R) :
    productProjection param param' =
      pullback.snd (family param).map (family param').map ≫ (family param').map :=
  pullback.condition

theorem isProper_productProjection {param param' : R} (h : (family param).IsElliptic)
    (h' : (family param').IsElliptic) : IsProper (productProjection param param') := by
  let : IsProper (family param).map := h.1
  let : IsProper (family param').map := h'.1
  infer_instance

theorem smoothOfRelativeDimension_productProjection {param param' : R}
    (h : (family param).IsElliptic) (h' : (family param').IsElliptic) :
    SmoothOfRelativeDimension 2 (productProjection param param') := by
  let : SmoothOfRelativeDimension 1 (family param).map := h.2.1
  let : SmoothOfRelativeDimension 1 (family param').map := h'.2.1
  exact smoothOfRelativeDimension_comp (n := 1) (m := 1)
    (pullback.fst (family param).map (family param').map) (family param).map

/-- The map of products coming from the two changes of coefficients. -/
def productMap (f : R →+* S) (param param' : R) :
    product (f param) (f param') ⟶ product param param' :=
  pullback.lift (pullback.fst _ _ ≫ mapFamily f param) (pullback.snd _ _ ≫ mapFamily f param')
    (by rw [Category.assoc, (isPullback_mapFamily f param).w,
      Category.assoc, (isPullback_mapFamily f param').w, ← Category.assoc, pullback.condition,
      Category.assoc])

@[reassoc (attr := simp)]
theorem productMap_fst (f : R →+* S) (param param' : R) :
    productMap f param param' ≫ pullback.fst (family param).map (family param').map =
      pullback.fst _ _ ≫ mapFamily f param := by
  unfold productMap
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem productMap_snd (f : R →+* S) (param param' : R) :
    productMap f param param' ≫ pullback.snd (family param).map (family param').map =
      pullback.snd _ _ ≫ mapFamily f param' := by
  unfold productMap
  exact pullback.lift_snd _ _ _

theorem isPullback_productMap (f : R →+* S) (param param' : R) :
    IsPullback (productMap f param param') (productProjection (f param) (f param'))
      (productProjection param param') (Spec.map (CommRingCat.ofHom f)) := by
  let h := isPullback_mapFamily f param
  let h' := isPullback_mapFamily f param'
  refine IsPullback.mk' ?_ ?_ ?_
  · simp only [productProjection, productMap_fst_assoc, h.w, Category.assoc]
  · intro T a b hab hbase
    apply pullback.hom_ext
    · apply h.hom_ext
      · simpa only [Category.assoc, productMap_fst] using
          congrArg (fun m => m ≫ pullback.fst (family param).map (family param').map) hab
      · exact hbase
    · apply h'.hom_ext
      · simpa only [Category.assoc, productMap_snd] using
          congrArg (fun m => m ≫ pullback.snd (family param).map (family param').map) hab
      · simpa only [productProjection_eq_snd (f param) (f param'), Category.assoc] using hbase
  · intro T a b hab
    have hab₁ :
        (a ≫ pullback.fst _ _) ≫ (family param).map = b ≫ Spec.map (CommRingCat.ofHom f) := by
      simpa only [productProjection, Category.assoc] using hab
    have hab₂ :
        (a ≫ pullback.snd _ _) ≫ (family param').map = b ≫ Spec.map (CommRingCat.ofHom f) := by
      simpa only [productProjection_eq_snd param param', Category.assoc] using hab
    let l := h.lift (a ≫ pullback.fst _ _) b hab₁
    let l' := h'.lift (a ≫ pullback.snd _ _) b hab₂
    have hl : l ≫ (family (f param)).map = b := h.lift_snd _ _ _
    have hl' : l' ≫ (family (f param')).map = b := h'.lift_snd _ _ _
    refine ⟨pullback.lift l l' (hl.trans hl'.symm), ?_, ?_⟩
    · apply pullback.hom_ext
      · simp only [Category.assoc, productMap_fst, pullback.lift_fst_assoc, l, IsPullback.lift_fst]
      · simp only [Category.assoc, productMap_snd, pullback.lift_snd_assoc, l', IsPullback.lift_fst]
    · simp only [productProjection, pullback.lift_fst_assoc, hl]

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

theorem isPullback_product_specialization (lifted lifted' : W₂) :
    IsPullback (productMap red lifted lifted')
      (productProjection (red lifted) (red lifted')) (productProjection lifted lifted')
      (wittReductionSpec p k) :=
  isPullback_productMap red lifted lifted'

/-- Any two lifts of nonsingular parameters give a smooth proper lift of the
product, including any choices of lifts of λ and λᵖ. -/
theorem isProper_smooth_product_witt [CharP k p] [PerfectRing k p] (hp₂ : p ≠ 2)
    (lifted lifted' : W₂) (h₀ : red lifted ≠ 0) (h₁ : red lifted ≠ 1)
    (h₀' : red lifted' ≠ 0) (h₁' : red lifted' ≠ 1) :
    IsProper (productProjection lifted lifted') ∧
      SmoothOfRelativeDimension 2 (productProjection lifted lifted') :=
  let h := isElliptic_family_witt p k hp₂ lifted h₀ h₁
  let h' := isElliptic_family_witt p k hp₂ lifted' h₀' h₁'
  ⟨isProper_productProjection h h', smoothOfRelativeDimension_productProjection h h'⟩

/-- The product attached to a Legendre parameter with vanishing obstruction
coefficient has a smooth proper Witt lift. The two lifted equations use the
chosen lift of the parameter and its p-th power. -/
theorem exists_legendre_product_witt [CharP k p] [IsAlgClosed k] (hp₂ : p ≠ 2) :
    ∃ lifted : W₂,
      (OddLegendre.cubic (red lifted) ^ ((p - 1) / 2)).coeff (p - 1) = 0 ∧
      red (lifted ^ p) = (red lifted) ^ p ∧
      IsProper (productProjection lifted (lifted ^ p)) ∧
      SmoothOfRelativeDimension 2 (productProjection lifted (lifted ^ p)) ∧
      IsPullback (productMap red lifted (lifted ^ p))
        (productProjection (red lifted) (red (lifted ^ p)))
        (productProjection lifted (lifted ^ p)) (wittReductionSpec p k) := by
  obtain ⟨param, h₀, h₁, hcoeff, _⟩ :=
    OddLegendre.exists_legendre_witt_formal_obstruction p k hp₂
  obtain ⟨lifted, hlifted⟩ := OddLegendre.wittReduction_surjective p k param
  have hpow : red (lifted ^ p) = param ^ p := (map_pow red lifted p).trans
    (congrArg (· ^ p) hlifted)
  have hpow₁ : param ^ p ≠ 1 := by
    intro h
    exact h₁ ((frobenius k p).injective (h.trans (map_one (frobenius k p)).symm))
  obtain ⟨hproper, hsmooth⟩ := isProper_smooth_product_witt p k hp₂ lifted (lifted ^ p)
    (hlifted ▸ h₀) (hlifted ▸ h₁) (hpow ▸ pow_ne_zero p h₀) (hpow ▸ hpow₁)
  exact ⟨lifted, hlifted ▸ hcoeff, map_pow red lifted p, hproper, hsmooth,
    isPullback_product_specialization p k lifted (lifted ^ p)⟩

#print axioms isPullback_productMap
#print axioms isPullback_product_specialization
#print axioms isProper_smooth_product_witt
#print axioms exists_legendre_product_witt

end HartshorneC.IncidenceLegendre
