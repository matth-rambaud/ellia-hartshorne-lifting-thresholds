module

public import StacksFrontier.Topology.Dimension.NowhereDense
public import HartshorneC.IncidenceOddProjectionDerivative
public import HartshorneC.IncidenceOddProjectionAvoidance
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.Topology.Dimension.DimensionLEOne
public import StacksFrontier.RingTheory.GeometricallyIntegral.GenericFibre

/-! Sequential avoidance of common zeros of linear families on curves. -/

@[expose] public noncomputable section

open TopologicalSpace

namespace HartshorneC

/-- A nonzero scalar linear constraint can force a parameter to avoid
a prescribed proper submodule. -/
theorem exists_linearForm_avoiding_submodule {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] (A : Submodule k V) (hA : A ≠ ⊤) :
    ∃ ℓ : V →ₗ[k] k, ℓ ≠ 0 ∧ ∀ v, ℓ v ≠ 0 → v ∉ A := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
    by_contra h
    apply hA
    exact eq_top_iff.mpr fun w _ => by simpa using not_exists.mp h w
  have hq : A.mkQ v ≠ 0 := by
    exact fun he => hv ((Submodule.Quotient.mk_eq_zero A).mp he)
  obtain ⟨b, hb⟩ := Module.Free.exists_linearMap_apply_ne_zero k hq
  let ℓ := b.comp A.mkQ
  refine ⟨ℓ, fun he => hb (by simpa [ℓ] using DFunLike.congr_fun he v), ?_⟩
  intro w hw hz
  have hzero : A.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero A).mpr hz
  exact hw (by simp [ℓ, hzero])

/-- On a Noetherian curve, nonvanishing at one point of every component
leaves finitely many failures. Consequently two successive finite lists
of linear inequalities suffice to avoid simultaneous failure everywhere. -/
theorem exists_sequential_curve_avoidance_constraints {k V T : Type}
    [Field k] [AddCommGroup V] [Module k V] [TopologicalSpace T] [T0Space T]
    [NoetherianSpace T] [QuasiSober T] (hdim : topologicalKrullDim T ≤ 1)
    (A : T → Submodule k V) (hA : ∀ x, A x ≠ ⊤)
    (hclosed : ∀ v, IsClosed {x | v ∈ A x}) :
    ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → V →ₗ[k] k),
      (∀ i, ℓ i ≠ 0) ∧ ∀ v : V, (∀ i, ℓ i v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → V →ₗ[k] k),
        (∀ j, m j ≠ 0) ∧ ∀ w : V, (∀ j, m j w ≠ 0) →
          ∀ x : T, v ∉ A x ∨ w ∉ A x := by
  classical
  let C := irreducibleComponents T
  have hC : Finite C := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let x (c : C) : T := c.property.1.nonempty.choose
  have hx (c : C) : x c ∈ c.val := c.property.1.nonempty.choose_spec
  choose ℓ hℓ havoid using fun c : C => exists_linearForm_avoiding_submodule (A (x c)) (hA (x c))
  refine ⟨C, hC, ℓ, hℓ, fun v hv => ?_⟩
  let Z := {x : T | v ∈ A x}
  have hz : IsClosed Z := hclosed v
  have hnd : IsNowhereDense Z :=
    (hz.isNowhereDense_iff_forall_irreducibleComponents_not_subset).mpr fun c hc hsub =>
      havoid ⟨c, hc⟩ v (hv ⟨c, hc⟩) (hsub (hx ⟨c, hc⟩))
  have hZdim : topologicalKrullDim Z ≤ 0 :=
    hnd.topologicalKrullDim_le_of_le_natCast_succ hz 0 (by exact_mod_cast hdim)
  let : NoetherianSpace Z := Topology.IsInducing.subtypeVal.noetherianSpace
  let : QuasiSober Z := hz.isClosedEmbedding_subtypeVal.quasiSober
  let hZF : Finite Z := Set.finite_univ_iff.mp
    (Stacks.Topology.Dimension.finite_of_topologicalKrullDim_le_zero hZdim)
  choose m hm hmavoid using fun y : Z => exists_linearForm_avoiding_submodule (A y.val) (hA y.val)
  refine ⟨Z, hZF, m, hm, fun w hw x => ?_⟩
  by_cases hvx : v ∈ A x
  · exact Or.inr (hmavoid ⟨x, hvx⟩ w (hw ⟨x, hvx⟩))
  · exact Or.inl hvx

open AlgebraicGeometry CategoryTheory Stacks.Bertini Stacks.ProjectiveFromSections

def sectionVanishingSubmodule (D : FamilyDivisors.{0, 0}) (x : D.X) :
    Submodule D.k D.V :=
    { carrier := {u | (D.L.presheaf.Γgerm x).hom (D.sectionOf u) ∈ Stacks.ModuleStalk.maximalSmul D.L x}
      add_mem' := fun {v w} hv hw => by
        simp only [Set.mem_ofPred_eq, D.sectionOf_add, map_add] at hv hw ⊢
        exact Submodule.add_mem _ hv hw
      zero_mem' := by
        change (D.L.presheaf.Γgerm x).hom (D.ψ 0) ∈ Stacks.ModuleStalk.maximalSmul D.L x
        rw [map_zero]
        change (D.L.presheaf.Γgerm x).hom (0 : Γ(D.L, ⊤)) ∈ _
        rw [map_zero]
        exact Submodule.zero_mem _
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [D.sectionOf_smul, Stacks.ModuleStalk.Γgerm_smul]
        exact Submodule.smul_mem _ _ ha }

theorem mem_sectionVanishingSubmodule (D : FamilyDivisors.{0, 0})
    (x : D.X) (v : D.V) :
    v ∈ sectionVanishingSubmodule D x ↔
      x ∉ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v) := by
  change (D.L.presheaf.Γgerm x).hom (D.sectionOf v) ∈ Stacks.ModuleStalk.maximalSmul D.L x ↔ _
  rw [Stacks.Ample.mem_nonvanishingLocus_iff, not_not]

/-- At finitely many given points, scalar linear inequalities guarantee
that the first section is nonzero at all of them. -/
theorem exists_sections_finite_nonvanishing_constraints (D : FamilyDivisors.{0, 0})
    {I : Type} [Finite I] (x : I → D.X)
    (hgen : ∀ i, ∃ v, x i ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v)) :
    ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → D.V →ₗ[D.k] D.k),
      (∀ j, ℓ j ≠ 0) ∧ ∀ v, (∀ j, ℓ j v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → D.V →ₗ[D.k] D.k),
        (∀ j, m j ≠ 0) ∧ ∀ w : D.V, (∀ j, m j w ≠ 0) →
          ∀ i, x i ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v) := by
  have hA (i : I) : sectionVanishingSubmodule D (x i) ≠ ⊤ := by
    obtain ⟨v, hv⟩ := hgen i
    intro ht
    have hh : v ∈ sectionVanishingSubmodule D (x i) := ht ▸ Submodule.mem_top
    exact (mem_sectionVanishingSubmodule D (x i) v).mp hh hv
  choose ℓ hℓ hv using fun i => exists_linearForm_avoiding_submodule _ (hA i)
  refine ⟨I, inferInstance, ℓ, hℓ, fun v hcond =>
    ⟨Empty, inferInstance, Empty.elim, (fun j => j.elim), fun _ _ i => ?_⟩⟩
  exact not_not.mp (hv i v (hcond i) ∘ (mem_sectionVanishingSubmodule D (x i) v).mpr)

/-- A linear family generating an invertible module on a curve admits two
successive finite lists of constraints that ensure the resulting pair of
sections has no common zero. -/
theorem exists_sections_curve_avoidance_constraints (D : FamilyDivisors.{0, 0})
    [NoetherianSpace D.X] (hdim : topologicalKrullDim D.X ≤ 1) (hgen : D.Generates) :
    ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → D.V →ₗ[D.k] D.k),
      (∀ i, ℓ i ≠ 0) ∧ ∀ v : D.V, (∀ i, ℓ i v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → D.V →ₗ[D.k] D.k),
        (∀ j, m j ≠ 0) ∧ ∀ w : D.V, (∀ j, m j w ≠ 0) →
          ∀ x : D.X, x ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v) ∨
            x ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf w) := by
  let A := sectionVanishingSubmodule D
  have hb (x : D.X) (v : D.V) :
      v ∈ A x ↔ x ∉ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v) :=
    mem_sectionVanishingSubmodule D x v
  have hA (x : D.X) : A x ≠ ⊤ := by
    obtain ⟨v, hv⟩ := exists_mem_nvCover_of_generatesStalks D.sectionOf hgen x
    intro ht
    have hh : v ∈ A x := ht ▸ Submodule.mem_top
    exact (hb x v).mp hh hv
  have hc (v : D.V) : IsClosed {x | v ∈ A x} := by
    convert (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus D.X D.L (D.sectionOf v)).isClosed_compl using 1
    ext x
    exact hb x v
  obtain ⟨ι, hι, ℓ, hℓ, hℓavoid⟩ := exists_sequential_curve_avoidance_constraints hdim A hA hc
  refine ⟨ι, hι, ℓ, hℓ, fun v hv => ?_⟩
  obtain ⟨κ, hκ, m, hm, hmavoid⟩ := hℓavoid v hv
  refine ⟨κ, hκ, m, hm, fun w hw x => ?_⟩
  exact (hmavoid w hw x).imp
    (fun h => not_not.mp (h ∘ (hb x v).mpr)) (fun h => not_not.mp (h ∘ (hb x w).mpr))

/-- On a curve where an ambient family has a nonvanishing section at
every point, the two ordered lists can impose avoidance on the image of
the curve in the ambient scheme. -/
theorem exists_sections_on_curve_avoidance_constraints (D : FamilyDivisors.{0, 0})
    {Y : Scheme} (i : Y ⟶ D.X) [NoetherianSpace Y] (hdim : topologicalKrullDim Y ≤ 1)
    (hgen : ∀ y : Y, ∃ v, i y ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v)) :
    ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → D.V →ₗ[D.k] D.k),
      (∀ j, ℓ j ≠ 0) ∧ ∀ v : D.V, (∀ j, ℓ j v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → D.V →ₗ[D.k] D.k),
        (∀ j, m j ≠ 0) ∧ ∀ w : D.V, (∀ j, m j w ≠ 0) →
          ∀ y : Y, i y ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v) ∨
            i y ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf w) := by
  let R := restrictDerivativeFamily D i
  let : NoetherianSpace R.X := inferInstanceAs (NoetherianSpace Y)
  have he (y : Y) (v : D.V) :
      y ∈ Stacks.Ample.nonvanishingLocus R.L (R.sectionOf v) ↔
        i y ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v) := by
    change y ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback i).obj D.L)
        (pullbackGlobalSections i D.L (D.sectionOf v)) ↔ _
    rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
    rfl
  have hR : R.Generates :=
    Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem R.sectionOf fun y => by
      obtain ⟨v, hv⟩ := hgen y
      exact ⟨v, (he y v).mpr hv⟩
  obtain ⟨ι, hι, ℓ, hℓ, havoid⟩ := exists_sections_curve_avoidance_constraints R hdim hR
  refine ⟨ι, hι, ℓ, hℓ, fun v hv => ?_⟩
  obtain ⟨κ, hκ, m, hm, havoid⟩ := havoid v hv
  exact ⟨κ, hκ, m, hm, fun w hw y =>
    (havoid w hw y).imp (he y v).mp (he y w).mp⟩

/-- On the divisor of the second coordinate, away from the prescribed
singleton point, first and second linear constraint lists ensure no
common zero of the remaining two coordinates. -/
theorem exists_singleton_projection_constraints (D : FamilyDivisors.{0, 0})
    [NoetherianSpace D.X]
    (x : D.X) (hx : IsClosed ({x} : Set D.X))
    (s₀ s₁ : Γ(D.L, ⊤))
    (h₀ : x ∈ Stacks.Ample.nonvanishingLocus D.L s₀)
    (h₁ : x ∉ Stacks.Ample.nonvanishingLocus D.L s₁)
    (hvan : ∀ v, x ∉ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v))
    (hgen : ∀ y : D.X, y ≠ x → ∃ v, y ∈ Stacks.Ample.nonvanishingLocus D.L (D.sectionOf v))
    (hdim : topologicalKrullDim (zeroScheme D.X D.L s₁).subscheme ≤ 1) :
    ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → D.V →ₗ[D.k] D.k),
      (∀ j, ℓ j ≠ 0) ∧ ∀ v : D.V, (∀ j, ℓ j v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → D.V →ₗ[D.k] D.k),
        (∀ j, m j ≠ 0) ∧ ∀ w : D.V, (∀ j, m j w ≠ 0) →
          let σ : Fin 4 → Γ(D.L, ⊤) := Fin.cons s₀ ![s₁, D.sectionOf v, D.sectionOf w]
          ∃ hσ : GeneratesStalks σ,
            (projectionOfSections D.toBase σ hσ).base ⁻¹'
              {projectionOfSections D.toBase σ hσ x} = {x} := by
  let Z := zeroScheme D.X D.L s₁
  let U : Z.subscheme.Opens := ⟨Z.subschemeι.base ⁻¹' ({x}ᶜ : Set D.X),
    hx.isOpen_compl.preimage Z.subschemeι.continuous⟩
  let i := U.ι ≫ Z.subschemeι
  let : NoetherianSpace U.toScheme :=
    ((IsClosedImmersion.isClosedEmbedding Z.subschemeι).isEmbedding.comp
      U.ι.isOpenEmbedding.isEmbedding).noetherianSpace
  have hi (y : U.toScheme) : i y ≠ x := y.property
  have hd : topologicalKrullDim U.toScheme ≤ 1 :=
    U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim
  obtain ⟨ι, hι, ℓ, hℓ, havoid⟩ :=
    exists_sections_on_curve_avoidance_constraints D i hd (fun y => hgen (i y) (hi y))
  refine ⟨ι, hι, ℓ, hℓ, fun v hv => ?_⟩
  obtain ⟨κ, hκ, m, hm, havoid⟩ := havoid v hv
  refine ⟨κ, hκ, m, hm, fun w hw => ?_⟩
  have hσ := projectionOfSections_singleton_fibre_of_cover D.toBase x D.L s₀
    ![s₁, D.sectionOf v, D.sectionOf w] h₀
    (by intro j; fin_cases j <;> first | exact h₁ | exact hvan _)
    (by
      intro y hy
      by_cases hy₁ : y ∈ Stacks.Ample.nonvanishingLocus D.L s₁
      · exact ⟨0, hy₁⟩
      have hyZ : y ∈ Z.supportSet := not_not.mp
        (hy₁ ∘ (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme D.L s₁ y).mpr)
      obtain ⟨z, rfl⟩ : y ∈ Set.range Z.subschemeι := by
        rwa [Z.range_subschemeι]
      rcases havoid w hw (⟨z, hy⟩ : U.toScheme) with h | h
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩)
  exact hσ

/-- A nonzero vector-valued linear evaluation can be kept nonzero by
one scalar inequality. -/
theorem exists_linearForm_of_ne_zero {k V W : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (e : V →ₗ[k] W) (he : e ≠ 0) :
    ∃ ℓ : V →ₗ[k] k, ℓ ≠ 0 ∧ ∀ v, ℓ v ≠ 0 → e v ≠ 0 := by
  have hker : LinearMap.ker e ≠ ⊤ := by
    intro hk
    exact he (LinearMap.ker_eq_top.mp hk)
  exact exists_linearForm_avoiding_submodule (LinearMap.ker e) hker

/-- A finite collection of nonzero linear evaluations gives a first
list of scalar inequalities, with no second-stage requirements. -/
theorem exists_linear_evaluation_avoidance_constraints {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] {ι : Type} [Finite ι]
    (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (e : ∀ i, V →ₗ[k] W i) (he : ∀ i, e i ≠ 0) :
    ∃ (ι' : Type) (_ : Finite ι') (ℓ : ι' → V →ₗ[k] k),
      (∀ j, ℓ j ≠ 0) ∧ ∀ v, (∀ j, ℓ j v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → V →ₗ[k] k),
        (∀ j, m j ≠ 0) ∧ ∀ _w : V, (∀ j, m j _w ≠ 0) → ∀ i, e i v ≠ 0 := by
  choose ℓ hℓ hv using fun i => exists_linearForm_of_ne_zero (e i) (he i)
  exact ⟨ι, inferInstance, ℓ, hℓ, fun v hcond =>
    ⟨Empty, inferInstance, Empty.elim, (fun j => j.elim), fun _ _ i => hv i v (hcond i)⟩⟩

/-- At fixed points where the first coordinate has zero differential,
surjectivity on first derivatives supplies finite linear conditions on
the two next coordinates ensuring that their derivatives span. -/
theorem exists_rankTwo_avoidance_constraints {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] {ι : Type}
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
    (e : ∀ i, V →ₗ[k] (Fin 2 → K i)) (he : ∀ i, Function.Surjective (e i)) :
    ∃ ℓ : ι → V →ₗ[k] k, (∀ i, ℓ i ≠ 0) ∧ ∀ v : V, (∀ i, ℓ i v ≠ 0) →
      ∃ m : ι → V →ₗ[k] k, (∀ i, m i ≠ 0) ∧ ∀ w : V, (∀ i, m i w ≠ 0) →
        ∀ i, e i v 0 * e i w 1 - e i v 1 * e i w 0 ≠ 0 := by
  let e₀ (i : ι) : V →ₗ[k] K i := (LinearMap.proj 0).comp (e i)
  have he₀ (i : ι) : e₀ i ≠ 0 := by
    obtain ⟨v, hv⟩ := he i (fun _ => 1)
    intro h
    have hh := DFunLike.congr_fun h v
    change e i v 0 = 0 at hh
    simp [hv] at hh
  choose ℓ hℓ hv using fun i => exists_linearForm_of_ne_zero (e₀ i) (he₀ i)
  refine ⟨ℓ, hℓ, fun v hcond => ?_⟩
  let d (i : ι) : (Fin 2 → K i) →ₗ[k] K i :=
    { toFun := fun t => e i v 0 * t 1 - e i v 1 * t 0
      map_add' := fun a b => by simp only [Pi.add_apply, mul_add]; abel
      map_smul' := fun a t => by
        simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply]
        ring }
  have hd (i : ι) : (d i).comp (e i) ≠ 0 := by
    obtain ⟨w, hw⟩ := he i (Pi.single 1 1)
    intro hh
    have hz := DFunLike.congr_fun hh w
    change e i v 0 * e i w 1 - e i v 1 * e i w 0 = 0 at hz
    have hnz : e i v 0 ≠ 0 := hv i v (hcond i)
    exact hnz (by simpa [hw] using hz)
  choose m hm hw using fun i => exists_linearForm_of_ne_zero ((d i).comp (e i)) (hd i)
  exact ⟨m, hm, fun w hw' i => hw i w (hw' i)⟩

/-- Successive avoidance conditions for two properties can be imposed
together by taking disjoint unions of the two lists at each stage. -/
theorem merge_sequential_avoidance_constraints {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] {P Q : V → V → Prop}
    (hP : ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → V →ₗ[k] k),
      (∀ i, ℓ i ≠ 0) ∧ ∀ v, (∀ i, ℓ i v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → V →ₗ[k] k),
        (∀ j, m j ≠ 0) ∧ ∀ w, (∀ j, m j w ≠ 0) → P v w)
    (hQ : ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → V →ₗ[k] k),
      (∀ i, ℓ i ≠ 0) ∧ ∀ v, (∀ i, ℓ i v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → V →ₗ[k] k),
        (∀ j, m j ≠ 0) ∧ ∀ w, (∀ j, m j w ≠ 0) → Q v w) :
    ∃ (ι : Type) (_ : Finite ι) (ℓ : ι → V →ₗ[k] k),
      (∀ i, ℓ i ≠ 0) ∧ ∀ v, (∀ i, ℓ i v ≠ 0) →
      ∃ (κ : Type) (_ : Finite κ) (m : κ → V →ₗ[k] k),
        (∀ j, m j ≠ 0) ∧ ∀ w, (∀ j, m j w ≠ 0) → P v w ∧ Q v w := by
  obtain ⟨ιP, hιP, ℓP, hℓP, hp⟩ := hP
  obtain ⟨ιQ, hιQ, ℓQ, hℓQ, hq⟩ := hQ
  refine ⟨ιP ⊕ ιQ, inferInstance, Sum.elim ℓP ℓQ, ?_, ?_⟩
  · intro i
    exact Sum.rec hℓP hℓQ i
  · intro v hv
    obtain ⟨κP, hκP, mP, hmP, hp⟩ := hp v (fun i => hv (.inl i))
    obtain ⟨κQ, hκQ, mQ, hmQ, hq⟩ := hq v (fun i => hv (.inr i))
    refine ⟨κP ⊕ κQ, inferInstance, Sum.elim mP mQ, ?_, ?_⟩
    · intro j
      exact Sum.rec hmP hmQ j
    · intro w hw
      exact ⟨hp w (fun j => hw (.inl j)), hq w (fun j => hw (.inr j))⟩

#print axioms exists_linear_evaluation_avoidance_constraints
#print axioms merge_sequential_avoidance_constraints
#print axioms exists_rankTwo_avoidance_constraints
#print axioms exists_singleton_projection_constraints
#print axioms exists_sections_on_curve_avoidance_constraints
#print axioms exists_sections_finite_nonvanishing_constraints
#print axioms exists_sections_curve_avoidance_constraints
#print axioms exists_sequential_curve_avoidance_constraints

end HartshorneC
