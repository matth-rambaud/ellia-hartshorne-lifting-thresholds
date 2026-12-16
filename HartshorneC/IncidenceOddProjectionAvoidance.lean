module

public import HartshorneC.IncidenceOddProjection
public import HartshorneC.DivisorOddBertiniJets
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSectionsCotangent
public import StacksFrontier.AlgebraicGeometry.GeneratingSections.AmpleTwistGeneration
public import StacksFrontier.AlgebraicGeometry.Variety.SmoothOverField.InvertibleGlobalGeneration
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Canonical

/-! Avoidance for sections constrained to affine cosets, expressed by
homogenizing the cosets with one scalar coordinate. -/

@[expose] public noncomputable section

open TopologicalSpace

namespace HartshorneC

/-- One can choose one vector in each specified affine slice so that the
corresponding closed vanishing loci have empty intersection. -/
theorem exists_sections_avoiding_affine_vanishing
    {k V T : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [TopologicalSpace T] [NoetherianSpace T]
    (n : ℕ) (B : Fin n → T → Submodule k (V × k)) (hB : ∀ i x, B i x ≠ ⊤)
    (hclosed : ∀ i v, IsClosed {x | (v, (1 : k)) ∈ B i x})
    (Z : Set T) (hZ : IsClosed Z)
    (hdim : ∀ p : LTSeries (IrreducibleCloseds T), (p.last : Set T) ⊆ Z → p.length < n) :
    ∃ s : Fin n → V, ∀ x ∈ Z, ∃ i, (s i, (1 : k)) ∉ B i x := by
  classical
  induction n generalizing Z with
  | zero =>
      refine ⟨Fin.elim0, fun x hx => False.elim ?_⟩
      let C : IrreducibleCloseds T :=
        ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
      have h := hdim (RelSeries.singleton _ C)
        (show (C : Set T) ⊆ Z from closure_minimal (Set.singleton_subset_iff.mpr hx) hZ)
      simp at h
  | succ n ih =>
      obtain ⟨C, hCfin, hCc, hCi, hCZ⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
      let : Finite C := hCfin.to_subtype
      let x (c : C) : T := (hCi c.val c.property).nonempty.choose
      have hx (c : C) : x c ∈ c.val := (hCi c.val c.property).nonempty.choose_spec
      let K := LinearMap.ker (LinearMap.snd k V k)
      have hK : K ≠ ⊤ := by
        intro he
        have h : ((0 : V), (1 : k)) ∈ K := he ▸ Submodule.mem_top
        have : (1 : k) = 0 := h
        exact one_ne_zero this
      let A : Option C → Submodule k (V × k) := fun c => c.elim K (fun c => B 0 (x c))
      have hA : ∀ c, A c ≠ ⊤ := by
        intro c
        cases c with
        | none => exact hK
        | some c => exact hB 0 (x c)
      obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top A hA
      have hw₂ : w.2 ≠ 0 := hw none
      let v := w.2⁻¹ • w.1
      have hv (c : C) : (v, (1 : k)) ∉ B 0 (x c) := by
        have he : (v, (1 : k)) = w.2⁻¹ • w := by
          refine Prod.ext ?_ ?_
          · rfl
          · change (1 : k) = w.2⁻¹ * w.2
            exact (inv_mul_cancel₀ hw₂).symm
        rw [he, Submodule.smul_mem_iff_of_isUnit _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hw₂))]
        exact hw (some c)
      let Z' := Z ∩ {y | (v, (1 : k)) ∈ B 0 y}
      have hd' : ∀ p : LTSeries (IrreducibleCloseds T), (p.last : Set T) ⊆ Z' → p.length < n := by
        intro p hp
        obtain ⟨c, hc, hpc⟩ := isIrreducible_iff_sUnion_isClosed.mp
          p.last.isIrreducible hCfin.toFinset (by simpa using hCc)
          (by simpa only [Set.Finite.coe_toFinset, ← hCZ] using hp.trans Set.inter_subset_left)
        have hc' : c ∈ C := by simpa using hc
        let D : IrreducibleCloseds T := ⟨c, hCi c hc', hCc c hc'⟩
        have hlt : p.last < D := by
          refine lt_of_le_of_ne hpc fun heq => ?_
          have hx' : x ⟨c, hc'⟩ ∈ (p.last : Set T) := by
            rw [heq]
            exact hx ⟨c, hc'⟩
          exact hv ⟨c, hc'⟩ (hp hx').2
        simpa using hdim (p.snoc D hlt) (by
          simp only [RelSeries.last_snoc]
          rw [hCZ]
          exact Set.subset_sUnion_of_mem hc')
      obtain ⟨s, hs⟩ := ih (fun i => B i.succ) (fun i => hB i.succ)
        (fun i => hclosed i.succ) Z' (hZ.inter (hclosed 0 v)) hd'
      refine ⟨Fin.cons v s, fun y hy => ?_⟩
      by_cases hyv : (v, (1 : k)) ∈ B 0 y
      · obtain ⟨i, hi⟩ := hs y ⟨hy, hyv⟩
        exact ⟨i.succ, by simpa using hi⟩
      · exact ⟨0, by simpa using hyv⟩

open AlgebraicGeometry

/-- On a space of dimension at most two, three translates of a linear
system which generates away from a point can be chosen with no common
zero away from that point. -/
theorem exists_three_sections_in_cosets_avoiding_compl
    {k : Type} [Field k] [Infinite k] {X : Scheme} [NoetherianSpace X]
    (f : X ⟶ Spec (.of k)) (hdim : topologicalKrullDim X ≤ 2) (x : X)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (V : Type) [AddCommGroup V] [Module k V] :
    letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap f)
    ∀ (ψ : V →ₗ[k] Γ(L, ⊤)) (t : Fin 3 → Γ(L, ⊤)),
      (∀ y : X, y ≠ x → ∃ v, y ∈ Stacks.Ample.nonvanishingLocus L (ψ v)) →
      ∃ (s : Fin 3 → V), ∀ y : X, y ≠ x →
        ∃ i, y ∈ Stacks.Ample.nonvanishingLocus L (ψ (s i) + t i) := by
  let : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap f)
  intro ψ t hgen
  let T := ↥({y : X | y ≠ x} : Set X)
  let : NoetherianSpace T := Topology.IsInducing.subtypeVal.noetherianSpace
  let e (i : Fin 3) : V × k →ₗ[k] Γ(L, ⊤) :=
    ψ.coprod (LinearMap.id.smulRight (t i))
  let B (i : Fin 3) (y : T) : Submodule k (V × k) :=
    { carrier := {u | (L.presheaf.Γgerm y.val).hom (e i u) ∈ Stacks.ModuleStalk.maximalSmul L y.val}
      add_mem' := fun {a b} ha hb => by
        simpa only [Set.mem_ofPred_eq, map_add] using Submodule.add_mem _ ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_smul, show c • e i a = (baseRingMap f c) • e i a from rfl,
          Stacks.ModuleStalk.Γgerm_smul]
        exact Submodule.smul_mem _ _ ha }
  have hb (i : Fin 3) (y : T) (u : V × k) :
      u ∈ B i y ↔ y.val ∉ Stacks.Ample.nonvanishingLocus L (e i u) := by
    change (L.presheaf.Γgerm y.val).hom (e i u) ∈ Stacks.ModuleStalk.maximalSmul L y.val ↔ _
    rw [Stacks.Ample.mem_nonvanishingLocus_iff, not_not]
  have hB (i : Fin 3) (y : T) : B i y ≠ ⊤ := by
    obtain ⟨v, hv⟩ := hgen y.val y.property
    intro ht
    have hm : (v, 0) ∈ B i y := ht ▸ Submodule.mem_top
    exact (hb i y (v, 0)).mp hm (by simpa [e] using hv)
  have hc (i : Fin 3) (v : V) : IsClosed {y : T | (v, (1 : k)) ∈ B i y} := by
    have h := (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X L (e i (v, 1))).isClosed_compl
    convert h.preimage (continuous_subtypeVal : Continuous (Subtype.val : T → X)) using 1
    ext y
    exact hb i y (v, 1)
  have hd : topologicalKrullDim T ≤ 2 := Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hdim
  obtain ⟨s, hs⟩ := exists_sections_avoiding_affine_vanishing 3 B hB hc Set.univ isClosed_univ
    (fun p _ => Nat.lt_succ_of_le (by exact_mod_cast (Order.LTSeries.length_le_krullDim p).trans hd))
  refine ⟨s, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := hs ⟨y, hy⟩ trivial
  exact ⟨i, by simpa [e] using not_not.mp (fun h => hi ((hb i ⟨y, hy⟩ (s i, 1)).mpr h))⟩

open CategoryTheory Stacks.ProjectiveFromSections

/-- Four sections define a projection with a singleton fibre if the last
three vanish precisely together at that point and the first is nonzero there. -/
theorem projectionOfSections_singleton_fibre_of_cover
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k)) (x : X)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (t₀ : Γ(L, ⊤)) (t : Fin 3 → Γ(L, ⊤))
    (hx : x ∈ Stacks.Ample.nonvanishingLocus L t₀)
    (hxvan : ∀ i, x ∉ Stacks.Ample.nonvanishingLocus L (t i))
    (hs : ∀ y : X, y ≠ x → ∃ i, y ∈ Stacks.Ample.nonvanishingLocus L (t i)) :
    let σ : Fin 4 → Γ(L, ⊤) := Fin.cons t₀ t
    ∃ hσ : GeneratesStalks σ,
      (projectionOfSections f σ hσ).base ⁻¹' {projectionOfSections f σ hσ x} = {x} := by
  let σ : Fin 4 → Γ(L, ⊤) := Fin.cons t₀ t
  have hσ : GeneratesStalks σ := by
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem σ fun y => ?_
    by_cases hy : y = x
    · subst y
      exact ⟨0, hx⟩
    · obtain ⟨i, hi⟩ := hs y hy
      exact ⟨i.succ, hi⟩
  refine ⟨hσ, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    by_contra hne
    obtain ⟨i, hi⟩ := hs y hne
    let g := toProjectiveSpaceOver σ hσ f
    have hg : g y = g x := (projectionSpaceIso (.of k)).inv.isOpenEmbedding.injective
        (show (projectionSpaceIso (.of k)).inv (g y) =
          (projectionSpaceIso (.of k)).inv (g x) from hy)
    let U := projectiveSpaceOver.standardChart 3 (Spec (.of k)) i.succ
    have hpre : g ⁻¹ᵁ U = nvCover σ i.succ :=
      Stacks.AmpleImmersionReduction.preimage_standardChart σ hσ g
        (ι_toProjectiveSpaceOver σ hσ f) i.succ
    have hyU : g y ∈ U := by
      change y ∈ g ⁻¹ᵁ U
      rw [hpre]
      exact hi
    have hxU : x ∈ g ⁻¹ᵁ U := by
      change g x ∈ U
      exact hg ▸ hyU
    rw [hpre] at hxU
    exact hxvan i hxU
  · rintro y rfl
    rfl

/-- If the corrections and prescribed sections vanish at the chosen point,
the three corrected sections and an auxiliary nonvanishing section define
a projective morphism with that singleton fibre. -/
theorem exists_projectionOfSections_singleton_fibre
    {k : Type} [Field k] [Infinite k] {X : Scheme} [NoetherianSpace X]
    (f : X ⟶ Spec (.of k)) (hdim : topologicalKrullDim X ≤ 2) (x : X)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (V : Type) [AddCommGroup V] [Module k V] :
    letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap f)
    ∀ (ψ : V →ₗ[k] Γ(L, ⊤)) (t : Fin 3 → Γ(L, ⊤)) (t₀ : Γ(L, ⊤)),
      (∀ y : X, y ≠ x → ∃ v, y ∈ Stacks.Ample.nonvanishingLocus L (ψ v)) →
      (∀ i v, x ∉ Stacks.Ample.nonvanishingLocus L (ψ v + t i)) →
      x ∈ Stacks.Ample.nonvanishingLocus L t₀ →
      ∃ (s : Fin 3 → V),
        let σ : Fin 4 → Γ(L, ⊤) := Fin.cons t₀ (fun i => ψ (s i) + t i)
        ∃ hσ : GeneratesStalks σ,
          (projectionOfSections f σ hσ).base ⁻¹' {projectionOfSections f σ hσ x} = {x} := by
  let : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap f)
  intro ψ t t₀ hgen hxvan hx
  obtain ⟨s, hs⟩ := exists_three_sections_in_cosets_avoiding_compl f hdim x L V ψ t hgen
  let σ : Fin 4 → Γ(L, ⊤) := Fin.cons t₀ (fun i => ψ (s i) + t i)
  exact ⟨s, projectionOfSections_singleton_fibre_of_cover f x L t₀
    (fun i => ψ (s i) + t i) hx (fun i => hxvan i (s i)) hs⟩

open Stacks.Ample Stacks.SectionsVanishingOnSubscheme

/-- A positive, arbitrarily high power of an ample sheaf on a proper surface
has a four-section projection with a prescribed closed singleton fibre. -/
theorem exists_high_power_projection_singleton_fibre
    {k : Type} [Field k] [Infinite k] {X : Scheme} [NoetherianSpace X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 2)
    (x : X) (hx : IsClosed ({x} : Set X))
    (H : X.Modules) [IsInvertibleModule X H] (hH : Scheme.Modules.IsAmple X H) (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧
      let L := tensorPowModule X H (d : ℤ)
      ∃ (s : Fin 4 → Γ(L, ⊤)) (hs : GeneratesStalks s),
        (projectionOfSections f s hs).base ⁻¹' {projectionOfSections f s hs x} = {x} := by
  let B : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X)
  have hB : (B.support : Set X) = {x} := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hxB : x ∈ B.support := by
    change x ∈ (B.support : Set X)
    rw [hB]
    rfl
  let ha := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨b, hb⟩ := exists_twist_vanishingSections_nonvanishing_off_support f B H ha
  obtain ⟨d, hd, σ, _⟩ :=
    Stacks.AmpleGlobalGeneration.exists_le_generatingSections_tensorPowModule H ha
      (max b.toNat N)
  have hbd : b ≤ (d : ℤ) := by
    have := (le_max_left b.toNat N).trans hd
    omega
  let L := tensorPowModule X H (d : ℤ)
  let a : σ.I → Γ(L, ⊤) := fun i =>
    Stacks.NonvanishingSpelling.sectionsEquiv X L (σ.s i)
  have haGen : GeneratesStalks a :=
    generatesStalks_of_epi_freeHomEquiv_symm a (by
      simpa only [a, Equiv.symm_apply_apply] using σ.epi)
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks a haGen x
  let V := vanishingSections k f B H (d : ℤ)
  let : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap f)
  let ψ : V →ₗ[k] Γ(L, ⊤) := (vanishingSections k f B H (d : ℤ)).subtype
  have hg (y : X) (hy : y ≠ x) : ∃ v, y ∈ nonvanishingLocus L (ψ v) := by
    obtain ⟨s, hs, hnv⟩ := hb d hbd y (by change y ∉ (B.support : Set X); rw [hB]; exact hy)
    exact ⟨⟨s, hs⟩, hnv⟩
  have hv (v : V) : x ∉ nonvanishingLocus L (ψ v) :=
    by
    rw [Stacks.Ample.mem_nonvanishingLocus_iff, not_not]
    exact Γgerm_mem_maximalSmul_of_mem_vanishingSections k f B H d x hxB v
  obtain ⟨s, hs, he⟩ :=
    exists_projectionOfSections_singleton_fibre f hdim x L V ψ (fun _ => 0) (a i) hg
      (fun _ v => by simpa only [add_zero] using hv v) hi
  exact ⟨d, (le_max_right b.toNat N).trans hd, _, hs, he⟩

#print axioms exists_high_power_projection_singleton_fibre
#print axioms exists_projectionOfSections_singleton_fibre
#print axioms exists_three_sections_in_cosets_avoiding_compl
#print axioms exists_sections_avoiding_affine_vanishing

end HartshorneC
