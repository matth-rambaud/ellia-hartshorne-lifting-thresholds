module

public import HartshorneC.DivisorOddBertiniSmooth
public import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.Basic
public import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
public import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.JetFinrank
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Canonical
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Substitution
public import HartshorneC.OddBertiniAvoidance
public import HartshorneC.SmoothDimension
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.SmoothDivisorDimension
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniVanishingCut
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionPullback
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkFree
public import StacksFrontier.AlgebraicGeometry.AffineDifferentials.Basic
public import StacksFrontier.AlgebraicGeometry.F6Rank136.SmoothIsNodal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniRationalMember
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.FreePresentation

/-! Bertini for the system of relative derivatives on the open where one
coordinate is a smooth parameter. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory TopologicalSpace
open Stacks.Bertini Stacks.ProjectiveFromSections

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false

/-- On a scheme over a curve over a field, differentiation along the curve
fibres is linear over the ground field. -/
def derivativeSections {k : Type} [Field k] {X S : Scheme}
    (g : X ⟶ S) (p : S ⟶ Spec (.of k)) :
    globalSections k (g ≫ p) X.unitModule →ₗ[k]
      globalSections k (g ≫ p) (relativeDifferentials g) where
  toFun := (universalRelativeDerivation g).d (X := .op ⊤)
  map_add' := map_add ((universalRelativeDerivation g).d (X := .op ⊤))
  map_smul' c a := by
    let d := universalRelativeDerivation g
    let cS : Γ(S, ⊤) := baseRingHom k p c
    let cX : Γ(X, ⊤) := baseRingHom k (g ≫ p) c
    have hc : cX = g.appTop cS := by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ p).appTop) c =
        g.appTop (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) c)
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ConcreteCategory.comp_apply]
    have hd : d.d (X := .op ⊤) cX = 0 := by
      rw [hc]
      have he : g.appLE ⊤ ⊤ (by rfl) = g.appTop := g.appLE_eq_app
      rw [← he]
      exact Stacks.AlgebraicGeometry.AffineDifferentials.d_appLE_eq_zero g _ d ⊤ ⊤ (by rfl) cS
    change d.d (X := .op ⊤) (cX * (show Γ(X, ⊤) from a)) = cX • d.d (X := .op ⊤) a
    rw [d.d_mul, hd, smul_zero]
    simp

/-- A linear family of functions on the smooth relative curve gives a
linear system in its relative cotangent line bundle. -/
def relativeDerivativeFamily {k : Type} [Field k] {X S : Scheme}
    (g : X ⟶ S) [SmoothOfRelativeDimension 1 g] (p : S ⟶ Spec (.of k))
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ψ : V →ₗ[k] globalSections k (g ≫ p) X.unitModule) : FamilyDivisors.{0, 0} where
  k := k
  X := X
  toBase := g ≫ p
  V := V
  L := relativeDifferentials g
  isInvertible := by
    let := g.isFiniteLocallyFreeOfRank_one_relativeDifferentials
    exact isInvertibleModule_of_isFiniteLocallyFreeOfRank_one _
  ψ := (derivativeSections g p).comp ψ
  basis := Module.finBasis k V

/-- First-jet surjectivity on a quasi-compact smooth open suffices for
a smooth cut, with additional finite open conditions on the coefficients. -/
theorem exists_smooth_derivative_cut (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k]
    [Smooth D.toBase] [QuasiCompact D.toBase] [NoetherianSpace D.universalDivisorScheme]
    (hgen : D.Generates) {n : ℕ} (hnr : n + 1 ≤ Nat.card D.basisIndex)
    (hX : topologicalKrullDim D.X ≤ (n : WithBot ℕ∞))
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) →
      topologicalKrullDimAt D.X x = (n : WithBot ℕ∞) ∧ Function.Surjective (D.evalVector x))
    {ι : Type*} [Finite ι] (ℓ : ι → D.V →ₗ[D.k] D.k) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ (v : D.V),
      Smooth ((Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf v)).subschemeι ≫ D.toBase) ∧
        ∀ i, ℓ i v ≠ 0 := by
  obtain ⟨U, hU, hUgood, -⟩ :=
    exists_smooth_parameterOpen_avoiding_finite D hgen hnr hX ∅ Set.finite_empty
      (fun _ hx => hx.elim) (fun x hx _ => hjet x hx)
  obtain ⟨U', hU', hg⟩ := D.smooth_specializedDivisor_forGeneral U hU hUgood
  obtain ⟨a, ha, hℓa⟩ := D.exists_parameterPoint_mem_and_ne_zero U' hU' ℓ hℓ
  exact ⟨_, D.smooth_zeroScheme_of_smooth_specializedDivisor a (hg D.k a ha a rfl), hℓa⟩

open Stacks.Divisors Stacks.ImmersionEvaluationSurjective IsLocalRing
open scoped Stacks.ModuleStalk

/-- A linear system restricts to a closed subscheme by pulling back all
its sections. -/
def restrictDerivativeFamily (D : FamilyDivisors.{0, 0}) {Y : Scheme}
    (i : Y ⟶ D.X) : FamilyDivisors.{0, 0} where
  k := D.k
  X := Y
  toBase := i ≫ D.toBase
  V := D.V
  L := (Scheme.Modules.pullback i).obj D.L
  isInvertible := Stacks.InvertiblePullback.isInvertibleModule_pullback i D.L
  ψ := (Stacks.SectionsVanishingOnSubscheme.pullbackSectionsLinear D.k D.toBase i D.L).comp D.ψ
  basis := D.basis

/-- In a line-bundle stalk frame, the condition of belonging to
`𝔪² Lₓ` is exactly membership of the coefficient in `𝔪²`. -/
theorem mem_maximalSqSmul_iff_coord {X : Scheme} (L : X.Modules) {x : X}
    {b w : L.presheaf.stalk x} (hb : IsStalkBasis L x b) :
    w ∈ maximalSqSmul L x ↔ hb.coord w ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  have he : (maximalSqSmul L x).map hb.coord.toLinearMap =
      (maximalIdeal (X.presheaf.stalk x) ^ 2 : Ideal (X.presheaf.stalk x)) := by
    rw [maximalSqSmul, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range,
      Ideal.smul_eq_mul, Ideal.mul_top]
  rw [← he]
  exact ⟨fun h => Submodule.mem_map.mpr ⟨w, h, rfl⟩,
    fun h => by
      obtain ⟨w', hw', hw⟩ := Submodule.mem_map.mp h
      exact hb.coord.injective hw ▸ hw'⟩

/-- The first-jet evaluation of a linear system remains surjective after
restriction to a closed subscheme. -/
theorem surjective_evalVector_restrictDerivativeFamily
    (D : FamilyDivisors.{0, 0}) {Y : Scheme} (i : Y ⟶ D.X) [IsClosedImmersion i]
    (y : Y) (h : Function.Surjective (D.evalVector (i y))) :
    Function.Surjective ((restrictDerivativeFamily D i).evalVector y) := by
  let L := D.L
  let L' := (Scheme.Modules.pullback i).obj L
  let x := i y
  obtain ⟨U, hU, b₀, hb⟩ := Stacks.InvertibleStalk.exists_germ_isStalkBasis L x
  let b := L.presheaf.germ U x hU b₀
  let b' := pullbackStalk i L y b
  have hb' : IsStalkBasis L' y b' := hb.pullbackStalk
  intro q
  obtain ⟨w', rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨c, hc⟩ := i.stalkMap_surjective y (hb'.coord w')
  let w : L.presheaf.stalk x := c • b
  have hw : pullbackStalk i L y w = w' := by
    rw [show w = c • b from rfl, pullbackStalk_smul, hc]
    exact hb'.smul_coord w'
  obtain ⟨v, hv⟩ := h (evalQuotientMk D.toBase x w)
  let a := (L.presheaf.Γgerm x).hom (D.sectionOf v)
  have ha : a - w ∈ maximalSqSmul L x := (Submodule.Quotient.eq _).mp hv
  have hcoord : hb.coord (a - w) ∈ maximalIdeal (D.X.presheaf.stalk x) ^ 2 :=
    (mem_maximalSqSmul_iff_coord L hb).mp ha
  have hmapMax :
      Ideal.map (i.stalkMap y).hom (maximalIdeal (D.X.presheaf.stalk x)) =
        maximalIdeal (Y.presheaf.stalk y) :=
    map_maximalIdeal_of_surjective (i.stalkMap y).hom (i.stalkMap_surjective y)
  have hcoord' : (i.stalkMap y).hom (hb.coord (a - w)) ∈
      maximalIdeal (Y.presheaf.stalk y) ^ 2 := by
    rw [← hmapMax, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hcoord
  have hsub :
      pullbackStalk i L y (a - w) = pullbackStalk i L y a - pullbackStalk i L y w := by
    let : Algebra (D.X.presheaf.stalk x) (Y.presheaf.stalk y) := (i.stalkMap y).hom.toAlgebra
    change (pullbackStalkBaseChange i L y).symm
      ((1 : Y.presheaf.stalk y) ⊗ₜ[D.X.presheaf.stalk x] (a - w)) = _
    rw [TensorProduct.tmul_sub, map_sub]
    rfl
  have hmod : pullbackStalk i L y (a - w) ∈ maximalSqSmul L' y := by
    apply (mem_maximalSqSmul_iff_coord L' hb').mpr
    rw [← hb.smul_coord (a - w), pullbackStalk_smul, hb'.coord_smul]
    exact hcoord'
  have hg : pullbackStalk i L y a =
      (L'.presheaf.Γgerm y).hom ((restrictDerivativeFamily D i).sectionOf v) := by
    change pullbackStalk i L y a = (L'.presheaf.Γgerm y).hom (pullbackGlobalSections i L (D.sectionOf v))
    rw [pullbackGlobalSections_eq_unit]
    exact pullbackStalk_germ i L y ⊤ trivial (D.sectionOf v)
  exact ⟨v, (Submodule.Quotient.eq _).mpr (by rwa [hsub, hw, hg] at hmod)⟩

/-- A jet-separating system has a smooth cut of the expected relative
dimension. Avoiding one closed point on each component keeps the cut
from containing any component. -/
theorem exists_smooth_derivative_cut_of_relativeDimension
    (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k] {r : ℕ}
    [SmoothOfRelativeDimension (r + 1) D.toBase] [QuasiCompact D.toBase]
    (hgen : D.Generates) (hnr : r + 2 ≤ Nat.card D.basisIndex)
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → Function.Surjective (D.evalVector x))
    {ι : Type*} [Finite ι] (ℓ : ι → D.V →ₗ[D.k] D.k) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ (v : D.V),
      SmoothOfRelativeDimension r
        ((Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf v)).subschemeι ≫ D.toBase) ∧
        ∀ i, ℓ i v ≠ 0 := by
  let : Smooth D.toBase := SmoothOfRelativeDimension.smooth (r + 1) _
  let : CompactSpace D.X := QuasiCompact.compactSpace_of_compactSpace D.toBase
  let : IsLocallyNoetherian D.X := LocallyOfFiniteType.isLocallyNoetherian D.toBase
  let : IsNoetherian D.X := ⟨⟩
  let C := irreducibleComponents D.X
  let : Finite C := NoetherianSpace.finite_irreducibleComponents.to_subtype
  have he (c : C) : ∃ x ∈ c.val, IsClosed ({x} : Set D.X) :=
    Stacks.SerreAffinenessCriterion.exists_isClosed_singleton_mem
      (isClosed_of_mem_irreducibleComponents _ c.property) c.property.1.nonempty
  choose z hz hzcl using he
  let Z : Set D.X := Set.range z
  have hZc : ∀ x ∈ Z, IsClosed ({x} : Set D.X) := by
    rintro _ ⟨c, rfl⟩
    exact hzcl c
  have hdim : topologicalKrullDim D.X ≤ ((r + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_iSup_dimAt D.X).trans_le
      (iSup_le fun x => (smooth_local_dimension (r + 1) D.toBase x).le)
  obtain ⟨U, hU, hsm, hav⟩ :=
    exists_smooth_parameterOpen_avoiding_finite D hgen hnr hdim Z (Set.finite_range _) hZc
      (fun x hx _ => ⟨smooth_local_dimension (r + 1) D.toBase x, hjet x hx⟩)
  obtain ⟨U', hU', hg⟩ := D.smooth_specializedDivisor_forGeneral U hU hsm
  have := D.irreducibleSpace_parameterBase
  have hUU : ((U ⊓ U' : D.parameterBase.Opens) : Set D.parameterBase).Nonempty := by
    obtain ⟨y, -, hy⟩ := (IrreducibleSpace.isIrreducible_univ D.parameterBase).2
      (U : Set D.parameterBase) (U' : Set D.parameterBase) U.isOpen U'.isOpen
      (by simpa using hU) (by simpa using hU')
    exact ⟨y, hy⟩
  obtain ⟨a, ha, hℓa⟩ := D.exists_parameterPoint_mem_and_ne_zero (U ⊓ U') hUU ℓ hℓ
  let v : D.V := ∑ i, a i • D.basis i
  have hs : Smooth ((Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf v)).subschemeι ≫
      D.toBase) :=
    D.smooth_zeroScheme_of_smooth_specializedDivisor a (hg D.k a (fun q => (ha q).2) a rfl)
  refine ⟨v, AlgebraicGeometry.GoodNeighbourhood.smoothOfRelativeDimension_zeroScheme
    D.toBase r D.L (D.sectionOf v) (fun η hη hmem => ?_) hs, hℓa⟩
  let c : C := ⟨closure ({η} : Set D.X), hη⟩
  have hzc : z c ∈ (D.divisor v).support := by
    refine closure_minimal (Set.singleton_subset_iff.mpr hmem) (D.divisor v).support.isClosed (hz c)
  obtain ⟨w, q, hw, hwz⟩ := OddSplit.member_incidence D a (z c) hzc
  apply hav w (by rw [hw]; exact (ha q).1)
  rw [hwz]
  exact ⟨c, rfl⟩

/-- On a smooth surface a jet-separating derivative system admits two
successive cuts of relative dimensions one and zero. The same coefficient
space controls both choices, including external linear inequalities. -/
theorem exists_two_smooth_derivative_cuts_with_condition
    (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k] [SmoothOfRelativeDimension 2 D.toBase]
    [QuasiCompact D.toBase] (hgen : D.Generates) (hnr : 3 ≤ Nat.card D.basisIndex)
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → Function.Surjective (D.evalVector x))
    {ι : Type*} [Finite ι]
    (ℓ : ι → D.V →ₗ[D.k] D.k) (hℓ : ∀ i, ℓ i ≠ 0)
    (P : D.V → D.V → Prop)
    (hP : ∀ v : D.V, SmoothOfRelativeDimension 1 ((D.divisor v).subschemeι ≫ D.toBase) →
      (∀ i, ℓ i v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → D.V →ₗ[D.k] D.k),
        (∀ j, m j ≠ 0) ∧ (∀ w, (∀ j, m j w ≠ 0) → P v w)) :
    ∃ (v w : D.V),
      let C := Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf v)
      let E := (Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf w)).comap C.subschemeι
      SmoothOfRelativeDimension 1 (C.subschemeι ≫ D.toBase) ∧
        SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ D.toBase) ∧
        (∀ i, ℓ i v ≠ 0) ∧ P v w := by
  obtain ⟨v, hC, hcv⟩ :=
    exists_smooth_derivative_cut_of_relativeDimension D (r := 1) hgen hnr hjet ℓ hℓ
  let C := Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf v)
  let i := C.subschemeι
  let D' := restrictDerivativeFamily D i
  let : IsAlgClosed D'.k := inferInstanceAs (IsAlgClosed D.k)
  have hC' : SmoothOfRelativeDimension 1 D'.toBase := hC
  let : QuasiCompact D'.toBase := inferInstanceAs (QuasiCompact (C.subschemeι ≫ D.toBase))
  have hgen' : D'.Generates :=
    generatesStalks_pullbackGlobalSections i D.L D.sectionOf hgen
  have hnr' : 0 + 2 ≤ Nat.card D'.basisIndex := (by decide : 0 + 2 ≤ 3).trans hnr
  have hjet' (y : D'.X) (hy : IsClosed ({y} : Set D'.X)) :
      Function.Surjective (D'.evalVector y) := by
    refine surjective_evalVector_restrictDerivativeFamily D i y (hjet (i y) ?_)
    simpa only [Set.image_singleton] using i.isClosedEmbedding.isClosedMap {y} hy
  obtain ⟨κ, hκ, m, hm, hPw⟩ := hP v hC hcv
  obtain ⟨w, hE, hcw⟩ :=
    exists_smooth_derivative_cut_of_relativeDimension D' (r := 0) hgen' hnr' hjet' m hm
  refine ⟨v, w, hC, ?_, hcv, hPw w hcw⟩
  have he : Stacks.Divisors.zeroScheme D'.X D'.L (D'.sectionOf w) =
      (Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf w)).comap i :=
    Stacks.Divisors.zeroScheme_pullback i D.L (D.sectionOf w)
  rw [he] at hE
  exact hE

/-- On a smooth surface a jet-separating derivative system admits two
successive cuts of relative dimensions one and zero. The same coefficient
space controls both choices, including external linear inequalities. -/
theorem exists_two_smooth_derivative_cuts
    (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k] [SmoothOfRelativeDimension 2 D.toBase]
    [QuasiCompact D.toBase] (hgen : D.Generates) (hnr : 3 ≤ Nat.card D.basisIndex)
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → Function.Surjective (D.evalVector x))
    {ι : Type*} {κ : Type} [Finite ι] [Finite κ]
    (ℓ : ι → D.V →ₗ[D.k] D.k) (hℓ : ∀ i, ℓ i ≠ 0)
    (m : κ → D.V →ₗ[D.k] D.k) (hm : ∀ j, m j ≠ 0) :
    ∃ (v w : D.V),
      let C := Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf v)
      let E := (Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf w)).comap C.subschemeι
      SmoothOfRelativeDimension 1 (C.subschemeι ≫ D.toBase) ∧
        SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ D.toBase) ∧
        (∀ i, ℓ i v ≠ 0) ∧ (∀ j, m j w ≠ 0) := by
  exact exists_two_smooth_derivative_cuts_with_condition D hgen hnr hjet ℓ hℓ
    (fun _ w => ∀ j, m j w ≠ 0)
    (fun _ _ _ => ⟨κ, inferInstance, m, hm, fun _ hw => hw⟩)

/-- On an open where a denominator section never vanishes, division by
that section carries the ambient linear system to a linear system of
functions on the open. -/
def ratioSectionsLinear {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k))
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] (t : Γ(L, ⊤)) (U : X.Opens)
    (hU : U ≤ nvOpen L t) :
    globalSections k f L →ₗ[k] globalSections k (U.ι ≫ f) U.toScheme.unitModule where
  toFun s := U.topIso.inv (div t hU (resT U s))
  map_add' s s' := by
    change U.topIso.inv (div t hU (resT U (s + s'))) =
      U.topIso.inv (div t hU (resT U s)) + U.topIso.inv (div t hU (resT U s'))
    rw [← map_add]
    apply congrArg U.topIso.inv
    symm
    apply eq_div
    rw [add_smul, div_smul, div_smul]
    exact (map_add (L.presheaf.map (homOfLE le_top).op).hom s s').symm
  map_smul' c s := by
    let r : Γ(X, ⊤) := baseRingHom k f c
    let r' : Γ(U.toScheme, ⊤) := baseRingHom k (U.ι ≫ f) c
    change U.topIso.inv (div t hU (resT U (r • (show Γ(L, ⊤) from s)))) =
      r' * U.topIso.inv (div t hU (resT U s))
    have hc : r' = U.topIso.inv (resO (le_top : U ≤ ⊤) r) := by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ (U.ι ≫ f).appTop) c = _
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ConcreteCategory.comp_apply]
      exact Stacks.ProjectiveSpaceChartRatio.ι_appTop_apply U r
    rw [hc, ← map_mul]
    apply congrArg U.topIso.inv
    symm
    apply eq_div
    rw [mul_smul, div_smul]
    exact (resM_smul (le_top : U ≤ ⊤) r s).symm

/-- The linear ratio system agrees with the ratios read in the existing
standard projective chart. -/
theorem ratioSectionsLinear_eq_resO_ratio {k : Type} [Field k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    (s : Fin 4 → Γ(L, ⊤)) (i j : Fin 4) (U : X.Opens) (hU : U ≤ nvCover s i) :
    ratioSectionsLinear f (s i) U hU (s j) = U.topIso.inv (resO hU (ratio s i j)) := by
  change U.topIso.inv (div (s i) hU (resT U (s j))) = _
  rw [eq_div (s i) hU (resO_ratio_smul s hU j)]

/-- Surjectivity on first jets at closed points includes generation of
the sheaf by the derivative sections. -/
theorem derivativeFamily_generates_of_surjective_evalVector (D : FamilyDivisors.{0, 0})
    [LocallyOfFiniteType D.toBase]
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → Function.Surjective (D.evalVector x)) :
    D.Generates := by
  refine generatesStalks_of_forall_isClosed_exists_mem_nonvanishingLocus
    D.toBase D.L D.sectionOf fun x hx => ?_
  obtain ⟨U, hU, b₀, hb⟩ := Stacks.InvertibleStalk.exists_germ_isStalkBasis D.L x
  let b := D.L.presheaf.germ U x hU b₀
  obtain ⟨v, hv⟩ := hjet x hx (evalQuotientMk D.toBase x b)
  refine ⟨v, ?_⟩
  rw [Stacks.Ample.mem_nonvanishingLocus_iff]
  intro hv₀
  have hd : (D.L.presheaf.Γgerm x).hom (D.sectionOf v) - b ∈ maximalSqSmul D.L x :=
    (Submodule.Quotient.eq _).mp hv
  have hle : maximalSqSmul D.L x ≤ Stacks.ModuleStalk.maximalSmul D.L x :=
    Submodule.smul_mono_left (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have hbad : b ∈ Stacks.ModuleStalk.maximalSmul D.L x := by
    have hh := Submodule.sub_mem (Stacks.ModuleStalk.maximalSmul D.L x) hv₀ (hle hd)
    simpa only [sub_sub_cancel] using hh
  exact Stacks.SectionProduct.notMem_maximalSmul_of_generates D.L x
    (fun w => (hb.surjective w).imp fun _ h => h.symm) hbad

/-- At a closed point of a smooth surface, a surjective first-jet
evaluation requires at least three parameters. -/
theorem derivativeFamily_three_le_card_basisIndex_of_surj_evalVector (D : FamilyDivisors.{0, 0})
    [IsAlgClosed D.k] [SmoothOfRelativeDimension 2 D.toBase]
    (x : D.X) (hx : IsClosed ({x} : Set D.X)) (h : Function.Surjective (D.evalVector x)) :
    3 ≤ Nat.card D.basisIndex := by
  let : Smooth D.toBase := SmoothOfRelativeDimension.smooth 2 _
  have hn := Stacks.JetFinrank.finrank_evalQuotient_of_isClosed (L := D.L) D.toBase x hx
    (smooth_local_dimension 2 D.toBase x)
  rw [D.natCard_basisIndex]
  change 2 + 1 ≤ _
  rw [← hn]
  exact LinearMap.finrank_le_finrank_of_surjective h

/-- The germ of the ratio on an open is the coefficient of the numerator
germ in the stalk basis given by the denominator. -/
theorem germ_ratioSectionsLinear_eq_coord {k : Type} [Field k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    (t s : Γ(L, ⊤)) (U : X.Opens) (hU : U ≤ nvOpen L t) (y : U.toScheme)
    (hb : IsStalkBasis L (U.ι y) ((L.presheaf.Γgerm (U.ι y)).hom t)) :
    (U.toScheme.presheaf.Γgerm y).hom (ratioSectionsLinear f t U hU s) =
      (U.ι.stalkMap y).hom (hb.coord ((L.presheaf.Γgerm (U.ι y)).hom s)) := by
  let x := U.ι y
  have hx : x ∈ U := y.property
  let r := div t hU (resT U s)
  let c := (X.presheaf.germ U x hx).hom r
  have hc : c • (L.presheaf.Γgerm x).hom t = (L.presheaf.Γgerm x).hom s := by
    have hh' := congrArg (L.presheaf.germ U x hx).hom (div_smul t hU (resT U s))
    rwa [Stacks.ModuleStalk.germ_smul,
      TopCat.Presheaf.germ_res_apply L.presheaf (homOfLE le_top) x hx t,
      TopCat.Presheaf.germ_res_apply L.presheaf (homOfLE le_top) x hx s] at hh'
  have he : c = hb.coord ((L.presheaf.Γgerm x).hom s) :=
    (hb.coord_smul c).symm.trans (congrArg hb.coord hc)
  change (U.toScheme.presheaf.Γgerm y).hom (U.topIso.inv r) = _
  rw [← he, ← Stacks.Smooth.opens_ι_appLE_top (W := U)]
  exact germ_appLE U.ι (le_of_eq U.ι_preimage_self.symm) y trivial hx r

#print axioms germ_ratioSectionsLinear_eq_coord
#print axioms derivativeFamily_generates_of_surjective_evalVector
#print axioms derivativeFamily_three_le_card_basisIndex_of_surj_evalVector
#print axioms ratioSectionsLinear_eq_resO_ratio
#print axioms exists_two_smooth_derivative_cuts
#print axioms exists_smooth_derivative_cut_of_relativeDimension
#print axioms surjective_evalVector_restrictDerivativeFamily
#print axioms derivativeSections
#print axioms relativeDerivativeFamily
#print axioms exists_smooth_derivative_cut

end HartshorneC
