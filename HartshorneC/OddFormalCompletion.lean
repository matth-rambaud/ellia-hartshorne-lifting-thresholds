module

public import HartshorneC.OddFormalAffine
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Infinitesimal neighborhoods of a nonbranch Legendre section

At every order the chart gives an isomorphism from the corresponding
neighborhood of the section to the truncation of the power series ring.
-/

@[expose] public noncomputable section

open scoped Polynomial

namespace HartshorneC.OddLegendre.FormalChart

open PowerSeries

variable {R : Type*} [CommRing R] {param a : R}

attribute [local instance] DiscreteTopology.instContinuousSMul in
private def evalNilpotent {S : Type*} [CommRing S] [Algebra R S]
    {t : S} (ht : IsNilpotent t) : PowerSeries R →ₐ[R] S :=
  letI : UniformSpace R := ⊥
  letI : UniformSpace S := ⊥
  PowerSeries.aeval ht.isTopologicallyNilpotent

attribute [local instance] DiscreteTopology.instContinuousSMul in
@[simp] private theorem evalNilpotent_X {S : Type*} [CommRing S] [Algebra R S]
    {t : S} (ht : IsNilpotent t) : evalNilpotent (R := R) ht PowerSeries.X = t := by
  let : UniformSpace R := ⊥
  let : UniformSpace S := ⊥
  rw [← Polynomial.coe_X, evalNilpotent, PowerSeries.aeval_coe, Polynomial.aeval_X]

private theorem algHom_ext_of_pow_zero {S : Type*} [CommRing S] [Algebra R S]
    {g h : PowerSeries R →ₐ[R] S} (n : ℕ) (hx : g PowerSeries.X = h PowerSeries.X) (hz : h PowerSeries.X ^ n = 0) : g = h := by
  let incl : R[X] →ₐ[R] PowerSeries R :=
    { Polynomial.coeToPowerSeries.ringHom with commutes' := fun r => Polynomial.coe_C r }
  have hx' : (g.comp incl) Polynomial.X = (h.comp incl) Polynomial.X := by
    change g (↑(Polynomial.X : R[X])) = h (↑(Polynomial.X : R[X]))
    simpa only [Polynomial.coe_X] using hx
  have hp := Polynomial.algHom_ext hx'
  ext s
  rw [s.eq_X_pow_mul_shift_add_trunc n]
  simpa only [map_add, map_mul, map_pow, hx, hz, zero_mul, zero_add] using
    (show g (s.trunc n : PowerSeries R) = h (s.trunc n : PowerSeries R) from
      AlgHom.congr_fun hp (s.trunc n))

/-- The ideal of the section at the origin of the formal chart. -/
def sectionIdeal (c : FormalChart param a) : Ideal (AffineRing param) :=
  RingHom.ker (constantCoeff.comp c.toPowerSeries.toRingHom)

/-- The centered affine parameter x-a. -/
def affineParameter (param a : R) : AffineRing param :=
  affineX param - algebraMap R _ a

@[simp] theorem toPowerSeries_affineParameter (c : FormalChart param a) :
    c.toPowerSeries (affineParameter param a) = PowerSeries.X := by
  simp [affineParameter, x, show algebraMap R (PowerSeries R) = C from rfl]

private theorem affineParameter_mem (c : FormalChart param a) :
    affineParameter param a ∈ c.sectionIdeal := by
  simp [sectionIdeal]

/-- The parameter ideal of the power series ring. -/
abbrev parameterIdeal : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X}

private theorem toPowerSeries_mapsIdeal (c : FormalChart param a) :
    Ideal.map c.toPowerSeries.toRingHom c.sectionIdeal ≤ parameterIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  intro z hz
  change c.toPowerSeries z ∈ Ideal.span {PowerSeries.X}
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  exact hz

private theorem toPowerSeries_mapsIdeal_pow (c : FormalChart param a) (n : ℕ) :
    c.sectionIdeal ^ n ≤ Ideal.comap c.toPowerSeries.toRingHom (parameterIdeal ^ n) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact pow_le_pow_left' c.toPowerSeries_mapsIdeal n

/-- The chart map modulo the nth powers of the section and parameter ideals. -/
def toJet (c : FormalChart param a) (n : ℕ) :
    (AffineRing param ⧸ c.sectionIdeal ^ n) →ₐ[R] (PowerSeries R ⧸ parameterIdeal (R := R) ^ n) :=
  Ideal.quotientMapₐ _ c.toPowerSeries (by exact toPowerSeries_mapsIdeal_pow c n)

@[simp] theorem toJet_mk (c : FormalChart param a) (n : ℕ) (z : AffineRing param) :
    c.toJet n (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (c.toPowerSeries z) :=
  Ideal.quotient_map_mkₐ _ c.toPowerSeries _

variable (c : FormalChart param a) (n : ℕ)

local notation "Aₙ" => AffineRing param ⧸ c.sectionIdeal ^ n
local notation "Pₙ" => PowerSeries R ⧸ parameterIdeal (R := R) ^ n

private def jetParam : Aₙ :=
  Ideal.Quotient.mk _ (affineParameter param a)

private theorem jetParam_pow : c.jetParam n ^ n = 0 := by
  rw [jetParam, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (c.affineParameter_mem) n

private theorem X_pow_eq_zero : (Ideal.Quotient.mk (parameterIdeal ^ n) (PowerSeries.X : PowerSeries R)) ^ n = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n

private def evaluateJet : PowerSeries R →ₐ[R] Aₙ :=
  evalNilpotent ⟨n, c.jetParam_pow n⟩

@[simp] private theorem evaluateJet_X : c.evaluateJet n PowerSeries.X = c.jetParam n := evalNilpotent_X _

private def fromJet : Pₙ →ₐ[R] Aₙ :=
  Ideal.Quotient.liftₐ _ (c.evaluateJet n) (by
    intro s hs
    rw [parameterIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
    obtain ⟨r, rfl⟩ := hs
    simp [c.jetParam_pow n])

@[simp] private theorem fromJet_mk (s : PowerSeries R) :
    c.fromJet n (Ideal.Quotient.mk _ s) = c.evaluateJet n s := rfl

private theorem toJet_comp_evaluateJet :
    (c.toJet n).comp (c.evaluateJet n) = Ideal.Quotient.mkₐ R (parameterIdeal (R := R) ^ n) := by
  apply algHom_ext_of_pow_zero n
  · rw [AlgHom.comp_apply, evaluateJet_X, jetParam, toJet_mk, toPowerSeries_affineParameter]
    rfl
  · exact X_pow_eq_zero n

private theorem evaluateJet_x :
    c.evaluateJet n c.x = Ideal.Quotient.mk _ (affineX param) := by
  rw [x, map_add, evaluateJet_X, jetParam, affineParameter, map_sub]
  change (c.evaluateJet n) (algebraMap R _ a) +
    (_ - (Ideal.Quotient.mkₐ R (c.sectionIdeal ^ n)) (algebraMap R _ a)) = _
  rw [AlgHom.commutes, AlgHom.commutes]
  ring

private theorem mk_sub_isNilpotent {z : AffineRing param} (hz : z ∈ c.sectionIdeal) :
    IsNilpotent (Ideal.Quotient.mk (c.sectionIdeal ^ n) z) :=
  ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hz n⟩

private theorem evaluateJet_y (h₂ : IsUnit (2 : R)) :
    c.evaluateJet n (c.y : PowerSeries R) = Ideal.Quotient.mk _ (affineY param) := by
  let f := c.evaluateJet n
  let z : Aₙ := f (c.y : PowerSeries R)
  let w : Aₙ := Ideal.Quotient.mk _ (affineY param)
  let b := constantCoeff (c.y : PowerSeries R)
  let B : Aₙ := algebraMap R _ b
  have hsq : z ^ 2 = w ^ 2 := by
    change f (c.y : PowerSeries R) ^ 2 = _
    rw [← map_pow, c.square_eq]
    change f (c.x * (c.x - 1) * (c.x - C param)) = _
    simp only [map_mul, map_sub, map_one, c.evaluateJet_x n, f]
    change _ = (Ideal.Quotient.mk (c.sectionIdeal ^ n) (affineY param)) ^ 2
    rw [← map_pow, affineY_sq, map_mul, map_mul, map_sub, map_sub, map_one]
    have hC : (c.evaluateJet n) (C param) =
        (Ideal.Quotient.mk (c.sectionIdeal ^ n)) (algebraMap R (AffineRing param) param) :=
      (c.evaluateJet n).commutes param
    rw [hC]
  have hz : IsNilpotent (z - B) := by
    obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.mpr (show constantCoeff ((c.y : PowerSeries R) - C b) = 0 by simp [b])
    have he : z - B = c.jetParam n * f r := by
      change f (c.y : PowerSeries R) - algebraMap R Aₙ b = _
      rw [← f.commutes, ← map_sub]
      change f ((c.y : PowerSeries R) - C b) = _
      rw [hr, map_mul]
      simp only [f, evaluateJet_X]
    rw [he]
    exact (Commute.all _ _).isNilpotent_mul_right ⟨n, c.jetParam_pow n⟩
  have hw : IsNilpotent (w - B) := by
    change IsNilpotent (Ideal.Quotient.mk (c.sectionIdeal ^ n) (affineY param) -
      algebraMap R Aₙ b)
    rw [← (Ideal.Quotient.mkₐ R (c.sectionIdeal ^ n)).commutes b]
    change IsNilpotent (Ideal.Quotient.mk (c.sectionIdeal ^ n) (affineY param) -
      Ideal.Quotient.mk _ (algebraMap R (AffineRing param) b))
    rw [← map_sub]
    apply c.mk_sub_isNilpotent n
    change constantCoeff (c.toPowerSeries (affineY param - algebraMap R _ b)) = 0
    simp [b, show algebraMap R (PowerSeries R) = C from rfl]
  have hsum : IsUnit (z + w) := by
    have hu : IsUnit (2 * B) := by
      rw [← map_ofNat (algebraMap R Aₙ) 2, ← show algebraMap R Aₙ b = B from rfl, ← map_mul]
      exact (h₂.mul (c.y.isUnit.map constantCoeff)).map (algebraMap R Aₙ)
    have hnil := (Commute.all _ _).isNilpotent_add hz hw
    convert hnil.isUnit_add_left_of_commute hu (Commute.all _ _) using 1
    ring
  have he : (z - w) * (z + w) = 0 := calc
    _ = z ^ 2 - w ^ 2 := by ring
    _ = 0 := sub_eq_zero.mpr hsq
  exact sub_eq_zero.mp (hsum.mul_right_cancel (by simpa using he))

private theorem evaluateJet_comp_toPowerSeries (h₂ : IsUnit (2 : R)) :
    (c.evaluateJet n).comp c.toPowerSeries = Ideal.Quotient.mkₐ R (c.sectionIdeal ^ n) := by
  apply affineAlgHom_ext
  · simpa only [AlgHom.comp_apply, toPowerSeries_affineX, Ideal.Quotient.mkₐ_eq_mk] using c.evaluateJet_x n
  · simpa only [AlgHom.comp_apply, toPowerSeries_affineY, Ideal.Quotient.mkₐ_eq_mk] using c.evaluateJet_y n h₂

private theorem toJet_bijective (h₂ : IsUnit (2 : R)) : Function.Bijective (c.toJet n) := by
  let e := AlgEquiv.ofAlgHom (c.toJet n) (c.fromJet n)
    (by
      apply AlgHom.ext
      intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      simpa only [fromJet_mk, AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk] using
        AlgHom.congr_fun (c.toJet_comp_evaluateJet n) r)
    (by
      apply AlgHom.ext
      intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      simpa only [toJet_mk, fromJet_mk, AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk] using
        AlgHom.congr_fun (c.evaluateJet_comp_toPowerSeries n h₂) r)
  exact e.bijective

/-- The Legendre chart identifies every infinitesimal neighborhood of the
section with the corresponding truncated power series ring. -/
def jetEquiv (h₂ : IsUnit (2 : R)) : Aₙ ≃ₐ[R] Pₙ :=
  AlgEquiv.ofBijective (c.toJet n) (by exact toJet_bijective c n h₂)

@[simp] theorem jetEquiv_mk (h₂ : IsUnit (2 : R)) (z : AffineRing param) :
    c.jetEquiv n h₂ (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (c.toPowerSeries z) :=
  c.toJet_mk n z

section Completion

local notation "J" => parameterIdeal (R := R)
local notation "I" => c.sectionIdeal
local notation "Ahat" => AdicCompletion c.sectionIdeal (AffineRing param)

private theorem factor_evalₐ {S : Type*} [CommRing S] (K : Ideal S)
    {m n : ℕ} (hmn : m ≤ n) (z : AdicCompletion K S) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ K n z) =
      AdicCompletion.evalₐ K m z := by
  have hn : K ^ n • ⊤ ≤ K ^ n := Ideal.mul_le_left
  have hm : K ^ m • ⊤ ≤ K ^ m := Ideal.mul_le_left
  rw [← AdicCompletion.factor_eval_eq_evalₐ K z hn, ← AdicCompletion.factor_eval_eq_evalₐ K z hm]
  rw [AdicCompletion.eval_apply, AdicCompletion.eval_apply]
  have he : Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
        (Ideal.Quotient.factor hn (z.val n)) =
      Ideal.Quotient.factor hm (AdicCompletion.transitionMap K S hmn (z.val n)) := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z.val n)
    rw [← hr]
    rfl
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
    (Ideal.Quotient.factor hn (z.val n)) = Ideal.Quotient.factor hm (z.val m)
  exact he.trans (congrArg (Ideal.Quotient.factor hm) (z.property hmn))

private theorem toJet_factor {m n : ℕ} (hmn : m ≤ n) (z : AffineRing param ⧸ I ^ n) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (c.toJet n z) =
      c.toJet m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) z) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [toJet_mk, Ideal.Quotient.factor_mk]

private theorem evaluateJet_factor {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp (c.evaluateJet n) =
      c.evaluateJet m := by
  apply algHom_ext_of_pow_zero m
  · rw [AlgHom.comp_apply, evaluateJet_X, evaluateJet_X, jetParam, jetParam,
      Ideal.Quotient.factorₐ_apply_mk]
  · rw [evaluateJet_X, jetParam_pow]

/-- The parameter map from series to the completed affine coordinate ring. -/
private def fromPowerSeries : PowerSeries R →ₐ[R] Ahat :=
  AdicCompletion.liftAlgHom I (fun n => evaluateJet c n)
    (by intro m n hmn; exact evaluateJet_factor c hmn)

private theorem eval_fromPowerSeries (n : ℕ) (s : PowerSeries R) :
    AdicCompletion.evalₐ I n (c.fromPowerSeries s) = c.evaluateJet n s := by
  unfold fromPowerSeries
  rw [AdicCompletion.evalₐ_liftAlgHom]

private theorem toJet_eval_compatible {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp
        ((c.toJet n).comp ((AdicCompletion.evalₐ I n).restrictScalars R)) =
      (c.toJet m).comp ((AdicCompletion.evalₐ I m).restrictScalars R) := by
  apply AlgHom.ext
  intro z
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Ideal.Quotient.factorₐ_apply]
  rw [toJet_factor c hmn, factor_evalₐ I hmn]

/-- The completion of the affine chart map, with values in the complete
power series ring. -/
def completedToPowerSeries : Ahat →ₐ[R] PowerSeries R :=
  let f := AdicCompletion.liftAlgHom J
    (fun n => (c.toJet n).comp ((AdicCompletion.evalₐ I n).restrictScalars R))
    (by intro m n hmn; exact toJet_eval_compatible c hmn)
  ((AdicCompletion.ofAlgEquiv J).symm.restrictScalars R).toAlgHom.comp f

private theorem mk_completedToPowerSeries (n : ℕ) (z : Ahat) :
    Ideal.Quotient.mk (J ^ n) (c.completedToPowerSeries z) =
      c.toJet n (AdicCompletion.evalₐ I n z) := by
  simp only [completedToPowerSeries, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.restrictScalars_apply, AdicCompletion.mk_ofAlgEquiv_symm]
  exact AdicCompletion.evalₐ_liftAlgHom J _ (fun hmn => toJet_eval_compatible c hmn) n z

private theorem completedToPowerSeries_left_inverse (h₂ : IsUnit (2 : R)) :
    Function.LeftInverse c.fromPowerSeries c.completedToPowerSeries := by
  intro z
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [eval_fromPowerSeries]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n z)
  have he := AlgHom.congr_fun (c.evaluateJet_comp_toPowerSeries n h₂) r
  change c.evaluateJet n (c.toPowerSeries r) = Ideal.Quotient.mk _ r at he
  have h := mk_completedToPowerSeries c n z
  rw [← hr, toJet_mk] at h
  have hh := congrArg (fromJet c n) h
  simp only [fromJet_mk] at hh
  exact hh.trans (he.trans hr)

private theorem completedToPowerSeries_right_inverse :
    Function.RightInverse c.fromPowerSeries c.completedToPowerSeries := by
  intro s
  apply (AdicCompletion.ofAlgEquiv J).injective
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.ofAlgEquiv_apply, AdicCompletion.ofAlgEquiv_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, mk_completedToPowerSeries,
    eval_fromPowerSeries]
  exact AlgHom.congr_fun (c.toJet_comp_evaluateJet n) s

/-- At the chosen section the completed coordinate ring is the power series
ring, with parameter given by the first coordinate minus its base value. -/
def completedEquiv (h₂ : IsUnit (2 : R)) : Ahat ≃ₐ[R] PowerSeries R :=
  AlgEquiv.ofBijective c.completedToPowerSeries ⟨
    by exact (completedToPowerSeries_left_inverse c h₂).injective,
    by exact (completedToPowerSeries_right_inverse c).surjective⟩

@[simp] theorem completedEquiv_of (h₂ : IsUnit (2 : R)) (z : AffineRing param) :
    c.completedEquiv h₂ (AdicCompletion.of I (AffineRing param) z) = c.toPowerSeries z := by
  change c.completedToPowerSeries _ = _
  apply (AdicCompletion.ofAlgEquiv J).injective
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.ofAlgEquiv_apply, AdicCompletion.ofAlgEquiv_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, mk_completedToPowerSeries,
    AdicCompletion.evalₐ_of, toJet_mk]

end Completion

#print axioms jetEquiv
#print axioms completedEquiv
#print axioms completedEquiv_of

end HartshorneC.OddLegendre.FormalChart
