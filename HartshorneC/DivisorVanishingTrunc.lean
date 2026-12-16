module

public import HartshorneC.DivisorFibre
public import HartshorneC.DivisorVanishingFiltration

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace HartshorneC

/-- On a flat truncation, Ext vanishing against the first quotient of an invertible
module implies Ext vanishing against that module. -/
theorem subsingleton_ext_of_trunc_quotient
    {R : Type} [CommRing R] [IsDomain R] (π : R) (hπ : π ≠ 0)
    (n j : ℕ) (hn : 0 < n) {X : Scheme} [HasExt.{0} X.Modules]
    (p : X ⟶ Spec (.of (Trunc π n))) [Flat p] (L F : X.Modules)
    [hF : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property F]
    (hv : Subsingleton (Ext.{0} L (cokernel (fibreScalarMul p F (truncMap π n π))) j)) :
    Subsingleton (Ext.{0} L F j) := by
  let t := truncMap π n π
  let μ : ℕ → (F ⟶ F) := fun m => fibreScalarMul p F (t ^ m)
  have : SheafOfModules.IsFiniteLocallyFreeOfRank F 1 :=
    (Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X F).mp
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hF)
  have ht : t ^ n = 0 := by
    dsimp [t]
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hnil : μ n = 0 := by
    ext U x
    change (fibreScalar p U (t ^ n)) • x = 0
    rw [ht, map_zero, zero_smul]
  have hcomp (m : ℕ) (_ : m < n) : μ 1 ≫ μ m = μ (m + 1) := by
    ext U x
    change fibreScalar p U (t ^ m) • (fibreScalar p U (t ^ 1) • x) =
      fibreScalar p U (t ^ (m + 1)) • x
    rw [smul_smul, ← map_mul, ← pow_add]
  have hex (m : ℕ) (hm : m < n) :
      ∃ hzero : μ 1 ≫ (μ m ≫ cokernel.π (μ (m + 1))) = 0,
        (ShortComplex.mk (μ 1) (μ m ≫ cokernel.π (μ (m + 1))) hzero).Exact := by
    simpa only [μ, pow_one] using fibre_graded_exact π hπ n m hm p F
  have hfirst : Subsingleton (Ext.{0} L (cokernel (μ 1)) j) := by simpa [μ, t] using hv
  exact subsingleton_ext_of_cokernel_filtration L μ n j hn hnil hcomp hex hfirst

/-- The first quotient can be computed as the special fibre pullback pushed
forward to the thickening. -/
theorem subsingleton_ext_of_trunc_fibre_pushforward
    {R K : Type} [CommRing R] [IsDomain R] [CommRing K] (π : R) (hπ : π ≠ 0)
    (n j : ℕ) (hn : 0 < n)
    (red : Trunc π n →+* K) (hs : Function.Surjective red)
    (hk : RingHom.ker red = Ideal.span {truncMap π n π})
    {X X₀ : Scheme} [HasExt.{0} X.Modules] {p : X ⟶ Spec (.of (Trunc π n))} [Flat p]
    {p₀ : X₀ ⟶ Spec (.of K)} {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red))) (L F : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property F]
    (hv : Subsingleton (Ext.{0} L
      ((Scheme.Modules.pushforward u).obj ((Scheme.Modules.pullback u).obj F)) j)) :
    Subsingleton (Ext.{0} L F j) := by
  obtain ⟨e, -⟩ := fibre_cokernelIso red (truncMap π n π) hs hk h F
  apply subsingleton_ext_of_trunc_quotient π hπ n j hn p L F
  refine ⟨fun x y => ?_⟩
  have hxy : x.comp (Ext.mk₀ e.hom) (add_zero j) =
      y.comp (Ext.mk₀ e.hom) (add_zero j) := Subsingleton.elim _ _
  simpa only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id,
    Ext.comp_mk₀_id] using
    congrArg (fun z => z.comp (Ext.mk₀ e.inv) (add_zero j)) hxy

end HartshorneC
