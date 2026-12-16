module

public import HartshorneC.DivisorKoszul
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace HartshorneC

universe u

variable {R : Type u} [CommRing R]

/-- Quotient by a single branch equation. -/
abbrev BranchQuotient (x : R) := R ⧸ Ideal.span ({x} : Set R)

def branchQuotientMap (x : R) : R →ₗ[R] BranchQuotient x :=
  (Ideal.Quotient.mkₐ R (Ideal.span ({x} : Set R))).toLinearMap

@[simp] theorem branchQuotientMap_apply (x r : R) :
    branchQuotientMap x r = Ideal.Quotient.mk (Ideal.span ({x} : Set R)) r := rfl

@[simp] theorem branchQuotientMap_self (x : R) : branchQuotientMap x x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)

/-- The two restrictions of a local function to the branches. -/
def branchDiagonal (x y : R) : R →ₗ[R] BranchQuotient x × BranchQuotient y :=
  (branchQuotientMap x).prod (branchQuotientMap y)

@[simp] theorem branchDiagonal_apply (x y r : R) :
    branchDiagonal x y r = (branchQuotientMap x r, branchQuotientMap y r) := rfl

theorem branch_span_left_le (x y : R) :
    Ideal.span ({x} : Set R) ≤ Ideal.span ({x, y} : Set R) :=
  Ideal.span_mono (by intro z hz; simp only [Set.mem_singleton_iff] at hz; subst z; simp)

theorem branch_span_right_le (x y : R) :
    Ideal.span ({y} : Set R) ≤ Ideal.span ({x, y} : Set R) :=
  Ideal.span_mono (by intro z hz; simp only [Set.mem_singleton_iff] at hz; subst z; simp)

/-- Difference of two functions restricted from the branches to the node. -/
def branchDifference (x y : R) :
    BranchQuotient x × BranchQuotient y →ₗ[R] R ⧸ Ideal.span ({x, y} : Set R) :=
  (Ideal.Quotient.factorₐ R (branch_span_left_le x y)).toLinearMap.coprod
    (-(Ideal.Quotient.factorₐ R (branch_span_right_le x y)).toLinearMap)

@[simp] theorem branchDifference_mk (x y r s : R) :
    branchDifference x y (branchQuotientMap x r, branchQuotientMap y s) =
      koszulQuotient x y r - koszulQuotient x y s := by
  change koszulQuotient x y r + (-koszulQuotient x y s) = _
  exact (sub_eq_add_neg _ _).symm

theorem branchDiagonal_mul_eq_zero (x y r : R) :
    branchDiagonal x y ((x * y) * r) = 0 := by
  have hx : branchQuotientMap x ((x * y) * r) = 0 := by
    rw [branchQuotientMap_apply, map_mul, map_mul]
    have h := branchQuotientMap_self x
    rw [branchQuotientMap_apply] at h
    rw [h, zero_mul, zero_mul]
  have hy : branchQuotientMap y ((x * y) * r) = 0 := by
    rw [branchQuotientMap_apply, map_mul, map_mul]
    have h := branchQuotientMap_self y
    rw [branchQuotientMap_apply] at h
    rw [h, mul_zero, zero_mul]
  exact Prod.ext hx hy

theorem branch_left_zero (x y : R) :
    ModuleCat.ofHom (LinearMap.lsmul R R (x * y)) ≫
      ModuleCat.ofHom (branchDiagonal x y).rangeRestrict = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact Subtype.ext (branchDiagonal_mul_eq_zero x y r)

theorem branch_right_zero (x y : R) :
    ModuleCat.ofHom (LinearMap.range (branchDiagonal x y)).subtype ≫
      ModuleCat.ofHom (branchDifference x y) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨r, hr⟩ := z.property
  change branchDifference x y (z : BranchQuotient x × BranchQuotient y) = 0
  rw [← hr, branchDiagonal_apply, branchDifference_mk, sub_self]

/-- The kernel of restriction to both branches is the ideal of their
product Cartier divisor. -/
theorem branchLeft_shortExact (x y : R) (hxy : IsLeftRegular (x * y))
    (hy : ∀ r : R, x ∣ y * r → x ∣ r) :
    (ShortComplex.mk (ModuleCat.ofHom (LinearMap.lsmul R R (x * y)))
      (ModuleCat.ofHom (branchDiagonal x y).rangeRestrict) (branch_left_zero x y)).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.moduleCat_exact_iff]
    intro r hr
    change (branchDiagonal x y).rangeRestrict r = 0 at hr
    have hp : branchDiagonal x y r = 0 := congrArg Subtype.val hr
    have hpₓ : x ∣ r := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hp))
    have hpᵧ : y ∣ r := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hp))
    obtain ⟨s, rfl⟩ := hpᵧ
    obtain ⟨z, rfl⟩ := hy s hpₓ
    refine ⟨z, ?_⟩
    change (x * y) * z = y * (x * z)
    ring
  · exact (ModuleCat.mono_iff_injective _).mpr hxy
  · exact (ModuleCat.epi_iff_surjective _).mpr (branchDiagonal x y).surjective_rangeRestrict

/-- Two functions on the branches glue exactly when they agree at the
intersection. -/
theorem branchRight_shortExact (x y : R) :
    (ShortComplex.mk (ModuleCat.ofHom (LinearMap.range (branchDiagonal x y)).subtype)
      (ModuleCat.ofHom (branchDifference x y)) (branch_right_zero x y)).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨p, q⟩ hpq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    change branchDifference x y (branchQuotientMap x r, branchQuotientMap y s) = 0 at hpq
    rw [branchDifference_mk] at hpq
    have hmem : r - s ∈ Ideal.span ({x, y} : Set R) :=
      Ideal.Quotient.eq.mp (sub_eq_zero.mp hpq)
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
    refine ⟨(branchDiagonal x y).rangeRestrict (r - a * x), ?_⟩
    change branchDiagonal x y (r - a * x) = (branchQuotientMap x r, branchQuotientMap y s)
    apply Prod.ext
    · apply Ideal.Quotient.eq.mpr
      exact Ideal.mem_span_singleton.mpr ⟨-a, by ring⟩
    · apply Ideal.Quotient.eq.mpr
      exact Ideal.mem_span_singleton.mpr ⟨b, by linear_combination -hab⟩
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro p
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective p
    refine ⟨(branchQuotientMap x r, branchQuotientMap y 0), ?_⟩
    change branchDifference x y (branchQuotientMap x r, branchQuotientMap y 0) = koszulQuotient x y r
    rw [branchDifference_mk, map_zero, sub_zero]

/-- On a Noetherian local ring, a regular sequence starting with a
nonunit has regular product. Krull intersection rules out an annihilator
of the second member divisible by every power of the first. -/
theorem branch_product_regular_of_local [IsNoetherianRing R] [IsLocalRing R]
    (x y : R) (hx : IsLeftRegular x) (hxn : ¬ IsUnit x)
    (hy : ∀ r : R, x ∣ y * r → x ∣ r) : IsLeftRegular (x * y) := by
  have hy₀ : IsLeftRegular y := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro r hr
    have hdiv (n : ℕ) (s : R) (hs : y * s = 0) : x ^ n ∣ s := by
      induction n generalizing s with
      | zero => simp
      | succ n ih =>
          obtain ⟨z, rfl⟩ := hy s (hs.symm ▸ dvd_zero x)
          have hz : y * z = 0 := by
            apply hx
            change x * (y * z) = x * 0
            linear_combination hs
          obtain ⟨w, hw⟩ := ih z hz
          exact ⟨w, by rw [hw, pow_succ']; ring⟩
    let I := Ideal.span ({x} : Set R)
    have hproper : I ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hxn
    have hmem : r ∈ ⨅ n : ℕ, I ^ n := by
      apply Ideal.mem_iInf.mpr
      intro n
      change r ∈ Ideal.span ({x} : Set R) ^ n
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hdiv n r hr
    rwa [I.iInf_pow_eq_bot_of_isLocalRing hproper, Ideal.mem_bot] at hmem
  exact hx.mul hy₀

/-- The local two-extension given by restriction to the two branches
followed by difference at the node. -/
def branchTwoExtension (x y : R) (hxy : IsLeftRegular (x * y))
    (hy : ∀ r : R, x ∣ y * r → x ∣ r) :
    TwoExtension (ModuleCat.of R R) (ModuleCat.of R (R ⧸ Ideal.span ({x, y} : Set R))) where
  B := ModuleCat.of R R
  I := ModuleCat.of R (LinearMap.range (branchDiagonal x y))
  D := ModuleCat.of R (BranchQuotient x × BranchQuotient y)
  f := ModuleCat.ofHom (LinearMap.lsmul R R (x * y))
  g := ModuleCat.ofHom (branchDiagonal x y).rangeRestrict
  h := ModuleCat.ofHom (LinearMap.range (branchDiagonal x y)).subtype
  k := ModuleCat.ofHom (branchDifference x y)
  fg := branch_left_zero x y
  hk := branch_right_zero x y
  left := branchLeft_shortExact x y hxy hy
  right := branchRight_shortExact x y

/-- Lift restriction to the first branch and zero on the second branch. -/
def branchAlongFirst (x y : R) : R →ₗ[R] BranchQuotient x × BranchQuotient y :=
  (branchQuotientMap x).prod 0

/-- Every element of the node ideal, restricted to the first branch and
zero on the second, comes from a function on the ambient ring. -/
def branchCompareToImage (x y : R) :
    Ideal.span ({x, y} : Set R) →ₗ[R] LinearMap.range (branchDiagonal x y) :=
  ((branchAlongFirst x y).comp (Ideal.span ({x, y} : Set R)).subtype).codRestrict _ (by
    intro r
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp r.property
    refine ⟨b * y, Prod.ext ?_ ?_⟩
    · change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (b * y) =
        Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (r : R)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-a, by linear_combination hab⟩)
    · change Ideal.Quotient.mk (Ideal.span ({y} : Set R)) (b * y) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨b, mul_comm b y⟩))

/-- Compare the Koszul and branch-difference sequences using the maps
prescribed by the local equations. -/
def koszulBranchComparison (x y : R) (hx : IsLeftRegular x)
    (hxy : IsLeftRegular (x * y)) (hy : ∀ r : R, x ∣ y * r → x ∣ r) :
    (koszulTwoExtension x y hx hy).Comparison (branchTwoExtension x y hxy hy) where
  mapB := ModuleCat.ofHom ((LinearMap.lsmul R R y).comp (LinearMap.snd R R R))
  mapI := ModuleCat.ofHom (branchCompareToImage x y)
  mapD := ModuleCat.ofHom (branchAlongFirst x y)
  comm_f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change y * (x * r) = (x * y) * r
    ring
  comm_g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    apply Prod.ext
    · change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (x * r.1 + y * r.2) =
        Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (y * r.2)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨r.1, by ring⟩)
    · change 0 = Ideal.Quotient.mk (Ideal.span ({y} : Set R)) (y * r.2)
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨r.2, rfl⟩)).symm
  comm_h := rfl
  comm_k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let r' : R := r
    change branchDifference x y (branchQuotientMap x r', 0) = koszulQuotient x y r'
    rw [← map_zero (branchQuotientMap y), branchDifference_mk, map_zero, sub_zero]

/-- The local branch-difference sequence gives the same Yoneda class as
the Koszul resolution. -/
theorem branch_yoneda_eq_koszul (x y : R) (hx : IsLeftRegular x)
    (hxy : IsLeftRegular (x * y)) (hy : ∀ r : R, x ∣ y * r → x ∣ r) :
    (branchTwoExtension x y hxy hy).yoneda = (koszulTwoExtension x y hx hy).yoneda :=
  ((koszulTwoExtension x y hx hy).yoneda_eq (koszulBranchComparison x y hx hxy hy)).symm

/-- The local class of the branch-difference sequence detects nonvanishing
of the residue of the coefficient at the node. -/
theorem branch_yoneda_comp_ne_zero_iff (x y t : R) (hx : IsLeftRegular x)
    (hxy : IsLeftRegular (x * y)) (hy : ∀ r : R, x ∣ y * r → x ∣ r) :
    (branchTwoExtension x y hxy hy).yoneda.comp (Ext.mk₀ (koszulCoefficient t)) (add_zero 2) ≠ 0 ↔
      Ideal.Quotient.mk (Ideal.span ({x, y} : Set R)) t ≠ 0 := by
  rw [branch_yoneda_eq_koszul x y hx hxy hy, koszul_yoneda_comp_ne_zero_iff x y t hx hy]

/-- The branch-difference extension for a local node whose maximal ideal is
generated by the two regular equations. -/
def localNodeTwoExtension [IsNoetherianRing R] [IsLocalRing R]
    (x y : R) (hx : IsLeftRegular x) (hy : ∀ r : R, x ∣ y * r → x ∣ r)
    (hnode : Ideal.span ({x, y} : Set R) = IsLocalRing.maximalIdeal R) :
    TwoExtension (ModuleCat.of R R) (ModuleCat.of R (R ⧸ Ideal.span ({x, y} : Set R))) :=
  let hmem : x ∈ IsLocalRing.maximalIdeal R := hnode ▸ Ideal.subset_span (by simp)
  let hxn : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp hmem
  branchTwoExtension x y (branch_product_regular_of_local x y hx hxn hy) hy

/-- At a local node the pushed-out branch class is nonzero exactly when
its coefficient has nonzero residue in the local residue field. -/
theorem localNode_yoneda_comp_ne_zero_iff [IsNoetherianRing R] [IsLocalRing R]
    (x y t : R) (hx : IsLeftRegular x) (hy : ∀ r : R, x ∣ y * r → x ∣ r)
    (hnode : Ideal.span ({x, y} : Set R) = IsLocalRing.maximalIdeal R) :
    (localNodeTwoExtension x y hx hy hnode).yoneda.comp (Ext.mk₀ (koszulCoefficient t))
      (add_zero 2) ≠ 0 ↔ IsLocalRing.residue R t ≠ 0 := by
  unfold localNodeTwoExtension
  rw [branch_yoneda_comp_ne_zero_iff x y t hx]
  apply not_congr
  rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.residue_eq_zero_iff, hnode]

universe w v u'

/-- Localizing to an identified branch-difference sequence at a node
detects a nonzero global pushout from its nonzero residue coefficient. -/
theorem yoneda_comp_ne_zero_of_branch_localization
    {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {L Z W : C} (E : TwoExtension L Z)
    (F : C ⥤ ModuleCat.{u} R) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (x y c : R) (hx : IsLeftRegular x) (hxy : IsLeftRegular (x * y))
    (hy : ∀ r : R, x ∣ y * r → x ∣ r)
    (t : L ⟶ W) (a : F.obj L ⟶ ModuleCat.of R R)
    (b : F.obj Z ≅ ModuleCat.of R (R ⧸ Ideal.span ({x, y} : Set R)))
    (q : F.obj W ⟶ ModuleCat.of R R)
    (hcompare : (E.map F).yoneda.comp (Ext.mk₀ a) (add_zero 2) =
      (Ext.mk₀ b.hom).comp (branchTwoExtension x y hxy hy).yoneda (zero_add 2))
    (ht : F.map t ≫ q = a ≫ koszulCoefficient c)
    (hnz : Ideal.Quotient.mk (Ideal.span ({x, y} : Set R)) c ≠ 0) :
    E.yoneda.comp (Ext.mk₀ t) (add_zero 2) ≠ 0 :=
  yoneda_comp_ne_zero_of_koszul_localization E F x y c hx hy t a b q
    (by simpa only [branch_yoneda_eq_koszul x y hx hxy hy] using hcompare) ht hnz

end HartshorneC
