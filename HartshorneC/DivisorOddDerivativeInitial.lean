module

public import HartshorneC.DivisorOddDerivativeFirstJets
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import HartshorneC.OddPairCurve

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open Stacks.Ample Stacks.Bertini Stacks.VeryAmpleFixedTwist Stacks.Divisors

namespace HartshorneC

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- Smoothness in the expected relative dimension holds over a nonempty
open of the parameter space. -/
theorem exists_smooth_derivative_parameterOpen_of_relativeDimension
    (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k] {r : ℕ}
    [SmoothOfRelativeDimension (r + 1) D.toBase] [QuasiCompact D.toBase]
    (hgen : D.Generates) (hnr : r + 2 ≤ Nat.card D.basisIndex)
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → Function.Surjective (D.evalVector x))
    : ∃ U : D.parameterBase.Opens, (U : Set D.parameterBase).Nonempty ∧
      ∀ a : Fin (Module.finrank D.k D.V) → D.k, (∀ q, D.parameterPoint a q ∈ U) →
        let v : D.V := ∑ i, a i • D.basis i
        SmoothOfRelativeDimension r ((D.divisor v).subschemeι ≫ D.toBase) := by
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
  refine ⟨U ⊓ U', hUU, fun a ha => ?_⟩
  let v : D.V := ∑ i, a i • D.basis i
  have hs : Smooth ((Stacks.Divisors.zeroScheme D.X D.L (D.sectionOf v)).subschemeι ≫
      D.toBase) :=
    D.smooth_zeroScheme_of_smooth_specializedDivisor a (hg D.k a (fun q => (ha q).2) a rfl)
  refine AlgebraicGeometry.GoodNeighbourhood.smoothOfRelativeDimension_zeroScheme
    D.toBase r D.L (D.sectionOf v) (fun η hη hmem => ?_) hs
  let c : C := ⟨closure ({η} : Set D.X), hη⟩
  have hzc : z c ∈ (D.divisor v).support := by
    refine closure_minimal (Set.singleton_subset_iff.mpr hmem) (D.divisor v).support.isClosed (hz c)
  obtain ⟨w, q, hw, hwz⟩ := OddSplit.member_incidence D a (z c) hzc
  apply hav w (by rw [hw]; exact (ha q).1)
  rw [hwz]
  exact ⟨c, rfl⟩


/-- The two members can each be smooth, with a transverse intersection. -/
theorem exists_two_smooth_transverse_members
    (D : FamilyDivisors.{0, 0}) [IsAlgClosed D.k] [SmoothOfRelativeDimension 2 D.toBase]
    [QuasiCompact D.toBase] (hgen : D.Generates) (hnr : 3 ≤ Nat.card D.basisIndex)
    (hjet : ∀ x : D.X, IsClosed ({x} : Set D.X) → Function.Surjective (D.evalVector x)) :
    ∃ (v w : D.V), v ≠ 0 ∧ w ≠ 0 ∧
      let C := D.divisor v
      let F := D.divisor w
      let E := F.comap C.subschemeι
      SmoothOfRelativeDimension 1 (C.subschemeι ≫ D.toBase) ∧
        SmoothOfRelativeDimension 1 (F.subschemeι ≫ D.toBase) ∧
        SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ D.toBase) := by
  have hn : 0 < Module.finrank D.k D.V := by
    rw [D.natCard_basisIndex] at hnr
    omega
  let j : Fin (Module.finrank D.k D.V) := ⟨0, hn⟩
  let ℓ : Unit → D.V →ₗ[D.k] D.k := fun _ => D.basis.coord j
  have hℓ (u : Unit) : ℓ u ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun h (D.basis j)
    simp [ℓ] at hh
  obtain ⟨U, hU, hUgood⟩ := exists_smooth_derivative_parameterOpen_of_relativeDimension
    D (r := 1) hgen hnr hjet
  obtain ⟨a, ha, hℓa⟩ := D.exists_parameterPoint_mem_and_ne_zero U hU ℓ hℓ
  let v : D.V := ∑ i, a i • D.basis i
  let C := D.divisor v
  let i := C.subschemeι
  have hv : v ≠ 0 := fun h => hℓa () (by rw [show (∑ i, a i • D.basis i) = v from rfl, h, map_zero])
  have hC : SmoothOfRelativeDimension 1 (i ≫ D.toBase) := hUgood a ha
  let D' := restrictDerivativeFamily D i
  let : IsAlgClosed D'.k := inferInstanceAs (IsAlgClosed D.k)
  let : SmoothOfRelativeDimension 1 D'.toBase := hC
  let : QuasiCompact D'.toBase := inferInstanceAs (QuasiCompact (i ≫ D.toBase))
  obtain ⟨hgen', hjet'⟩ := restrictDerivativeFamily_generates_and_surjective_evalVector D i hgen hjet
  obtain ⟨W, hW, hWgood⟩ := exists_smooth_derivative_parameterOpen_of_relativeDimension
    D' (r := 0) hgen' ((by decide : 2 ≤ 3).trans hnr) hjet'
  let W' : D.parameterBase.Opens := W
  have hW' : (W' : Set D.parameterBase).Nonempty := hW
  have := D.irreducibleSpace_parameterBase
  have hUW : ((U ⊓ W' : D.parameterBase.Opens) : Set D.parameterBase).Nonempty := by
    obtain ⟨q, -, hq⟩ := (IrreducibleSpace.isIrreducible_univ D.parameterBase).2
      (U : Set D.parameterBase) (W' : Set D.parameterBase) U.isOpen W'.isOpen
      (by simpa using hU) (by simpa using hW')
    exact ⟨q, hq⟩
  obtain ⟨b, hb, hℓb⟩ := D.exists_parameterPoint_mem_and_ne_zero (U ⊓ W') hUW ℓ hℓ
  let w : D.V := ∑ j, b j • D.basis j
  have hw : w ≠ 0 := fun h => hℓb () (by rw [show (∑ j, b j • D.basis j) = w from rfl, h, map_zero])
  refine ⟨v, w, hv, hw, hC, hUgood b (fun q => (hb q).1), ?_⟩
  have hE := hWgood b (fun q => (hb q).2)
  change SmoothOfRelativeDimension 0
    ((Stacks.Divisors.zeroScheme D'.X D'.L (D'.sectionOf w)).subschemeι ≫ i ≫ D.toBase) at hE
  have he : Stacks.Divisors.zeroScheme D'.X D'.L (D'.sectionOf w) = (D.divisor w).comap i :=
    Stacks.Divisors.zeroScheme_pullback i D.L (D.sectionOf w)
  rwa [he] at hE

/-- A nonempty smooth curve with zero-dimensional intersection with another
closed subscheme has a closed point outside the intersection. -/
theorem exists_closedPoint_on_smoothCurve_outside
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (C F : X.IdealSheafData) [Nonempty F.subscheme]
    (hF : SmoothOfRelativeDimension 1 (F.subschemeι ≫ f))
    (hE : SmoothOfRelativeDimension 0 ((F.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ x ∈ F.support ∧ x ∉ C.support := by
  let E := F.comap C.subschemeι
  let j := E.subschemeι ≫ C.subschemeι
  have hrange : Set.range j = (C.support : Set X) ∩ F.support := by
    change Set.range ((fun y : C.subscheme => C.subschemeι y) ∘
      (fun y : E.subscheme => E.subschemeι y)) = _
    rw [Set.range_comp, E.range_subschemeι]
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← C.range_subschemeι]
      exact ⟨⟨y, rfl⟩, by simpa [E, Scheme.IdealSheafData.support_comap] using hy⟩
    · rintro ⟨hy, hF⟩
      rw [← C.range_subschemeι] at hy
      obtain ⟨y, rfl⟩ := hy
      exact ⟨y, by simpa [E, Scheme.IdealSheafData.support_comap] using hF, rfl⟩
  have hnonempty : ((F.support : Set X) \ C.support).Nonempty := by
    by_contra hne
    have hsub : (F.support : Set X) ⊆ C.support := fun x hx => by
      by_contra hx'
      exact hne ⟨x, hx, hx'⟩
    have hEq : Set.range j = Set.range F.subschemeι := by
      rw [hrange, F.range_subschemeι, Set.inter_eq_right.mpr hsub]
    let e : E.subscheme ≃ₜ F.subscheme :=
      j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        ((Homeomorph.setCongr hEq).trans F.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.symm)
    let : Nonempty E.subscheme := ⟨e.symm (Classical.choice inferInstance)⟩
    have hd := e.isHomeomorph.topologicalKrullDim_eq _
    rw [smooth_dimension 0 (E.subschemeι ≫ C.subschemeι ≫ f),
      smooth_dimension 1 (F.subschemeι ≫ f)] at hd
    exact (by decide : (0 : WithBot ℕ∞) ≠ 1) hd
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, hxcl⟩ := nonempty_inter_closedPoints hnonempty
    (show IsLocallyClosed ((F.support : Set X) \ C.support) from
      ⟨(C.support : Set X)ᶜ, (F.support : Set X), C.support.isClosed.isOpen_compl,
        F.support.isClosed, by ext y; change (_ ∧ _) ↔ (_ ∧ _); exact and_comm⟩)
  exact ⟨x, hxcl, hx.1, hx.2⟩

/-- Sufficiently high powers of an ample line bundle on a smooth proper
integral surface admit two nonzero smooth transverse sections and a closed
point where only the second section vanishes. -/
theorem exists_eventually_smooth_transverse_sections
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f]
    (H : X.Modules) [IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      let L := tensorPowModule X H n
      ∃ (s₀ s₁ : Γ(L, ⊤)) (x₀ : X), s₀ ≠ 0 ∧ s₁ ≠ 0 ∧
        IsClosed ({x₀} : Set X) ∧
        x₀ ∈ nonvanishingLocus L s₀ ∧ x₀ ∉ nonvanishingLocus L s₁ ∧
        let C := Stacks.Divisors.zeroScheme X L s₀
        let F := Stacks.Divisors.zeroScheme X L s₁
        let E := F.comap C.subschemeι
        SmoothOfRelativeDimension 1 (C.subschemeι ≫ f) ∧
          SmoothOfRelativeDimension 1 (F.subschemeι ≫ f) ∧
          SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ f) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  let hA := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨N, -, hN⟩ := exists_eventually_familyImmersion_tensorPowModule f H hA inferInstance
  obtain ⟨x, _, hx⟩ := Stacks.SerreAffinenessCriterion.exists_isClosed_singleton_mem
    (isClosed_univ : IsClosed (Set.univ : Set X)) Set.univ_nonempty
  refine ⟨N, fun n hn => ?_⟩
  let L := tensorPowModule X H n
  let D := completeSectionFamily f L
  obtain ⟨hgen, hjet⟩ := completeSectionFamily_generates_and_surjective_evalVector f L (hN n hn)
  have hdim := hjet x hx
  have : Module.Finite k
      (Stacks.ImmersionEvaluationSurjective.evalQuotient D.toBase D.L x) :=
    Module.Finite.of_surjective (D.evalVector x) hdim
  have hr := LinearMap.finrank_ker_add_finrank_eq_of_surjective hdim
  rw [Stacks.JetFinrank.finrank_evalQuotient_of_isClosed f x hx (smooth_local_dimension 2 f x)] at hr
  have hnr : 3 ≤ Nat.card D.basisIndex := by
    rw [D.natCard_basisIndex]
    exact (Nat.le_add_left 3 _).trans (le_of_eq hr)
  obtain ⟨v,w,hv,hw,hC,hF,hE⟩ := exists_two_smooth_transverse_members D hgen hnr hjet
  let : SmoothOfRelativeDimension 1 ((D.divisor w).subschemeι ≫ D.toBase) := hF
  have : IsIntegral (D.divisor w).subscheme :=
    OddSplit.integral_member D (OddSplit.ample_of_family f L (hN n hn)) w hw
      (SmoothOfRelativeDimension.smooth 1 _)
  obtain ⟨x₀,hx₀,hxF,hxC⟩ := exists_closedPoint_on_smoothCurve_outside
    f (D.divisor v) (D.divisor w) hF hE
  refine ⟨v,w,x₀,hv,hw,hx₀,?_,?_,hC,hF,hE⟩
  · apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L v x₀).mpr
    rwa [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  · intro hnz
    have hc := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L w x₀).mp hnz
    rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support] at hc
    exact hc hxF

#print axioms exists_eventually_smooth_transverse_sections
#print axioms exists_closedPoint_on_smoothCurve_outside
#print axioms exists_two_smooth_transverse_members
#print axioms exists_smooth_derivative_parameterOpen_of_relativeDimension

end HartshorneC
