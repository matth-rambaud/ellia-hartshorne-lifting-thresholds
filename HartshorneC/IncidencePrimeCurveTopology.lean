module

public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import StacksFrontier.Topology.Dimension.DimensionLEOne

@[expose] public noncomputable section

namespace HartshorneC

open Set Order TopologicalSpace Topology
open IrreducibleCloseds (closureSingleton)

variable {X : Type} [TopologicalSpace X]

theorem primeCurve_exists_closed_point [JacobsonSpace X] {S : Set X}
    (hS : IsLocallyClosed S) (hne : S.Nonempty) :
    ∃ x ∈ S, IsClosed ({x} : Set X) :=
  nonempty_inter_closedPoints hne hS

theorem primeCurve_closed_of_finite_locus [JacobsonSpace X] [T0Space X]
    {S : Set X} (hS : IsClosed S) (hf : S.Finite) {x : X} (hx : x ∈ S) :
    IsClosed ({x} : Set X) := by
  let _ : Finite S := hf.to_subtype
  have : JacobsonSpace S := JacobsonSpace.of_isClosedEmbedding hS.isClosedEmbedding_subtypeVal
  have : DiscreteTopology S := JacobsonSpace.discreteTopology (Set.toFinite (closedPoints S))
  have he : IsClosed ((Subtype.val : S → X) '' ({⟨x, hx⟩} : Set S)) :=
    hS.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  simpa only [Set.image_singleton] using he

theorem primeCurve_finite_of_all_closed [NoetherianSpace X] [QuasiSober X]
    {S : Set X} (hS : IsClosed S) (hpts : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    S.Finite := by
  obtain ⟨T, hTfinite, hTcl, hTirr, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  rw [he]
  refine hTfinite.sUnion fun A ha => ?_
  obtain ⟨x, hx⟩ := QuasiSober.sober (hTirr A ha) (hTcl A ha)
  have hAx : x ∈ S := he ▸ Set.mem_sUnion.mpr ⟨A, ha, hx.mem⟩
  rw [← isGenericPoint_def.mp hx, (hpts x hAx).closure_eq]
  exact finite_singleton _

private theorem primeCurve_closureSingleton_lt [T0Space X] {x y : X}
    (h : y ∈ closure ({x} : Set X)) (hne : y ≠ x) :
    closureSingleton y < closureSingleton x := by
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr h
  refine lt_of_le_of_ne (specializes_iff_closure_subset.mp hxy) ?_
  intro he
  exact hne ((specializes_iff_closure_subset.mpr he.ge).antisymm hxy).eq

variable [T0Space X] [NoetherianSpace X] [QuasiSober X] [IrreducibleSpace X]

omit [T0Space X] [NoetherianSpace X] in
theorem primeCurve_ne_univ_of_all_closed (hdim : 0 < topologicalKrullDim X)
    {S : Set X} (hS : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    S ≠ univ := by
  intro he
  obtain ⟨η, hη⟩ := QuasiSober.sober (IrreducibleSpace.isIrreducible_univ X) isClosed_univ
  have hηclosed := hS η (he ▸ mem_univ η)
  have huniv : (Set.univ : Set X) = {η} := by
    rw [← isGenericPoint_def.mp hη, hηclosed.closure_eq]
  have hηeq (x : X) : x = η := mem_singleton_iff.mp (huniv ▸ mem_univ x)
  let _ : Subsingleton X := ⟨fun x y => (hηeq x).trans (hηeq y).symm⟩
  exact (not_le_of_gt hdim) (topologicalKrullDim_zero_of_discreteTopology X)

/-- In a surface, an irreducible proper closed set cut by a closed set
that misses one of its points leaves only finitely many closed points. -/
theorem primeCurve_finite_proper_cut (hdim : topologicalKrullDim X ≤ 2)
    {A B : Set X} (hA : IsClosed A) (hirr : IsIrreducible A) (hproper : A ≠ univ)
    (hB : IsClosed B) (hmiss : ¬ A ⊆ B) :
    (A ∩ B).Finite ∧ ∀ x ∈ A ∩ B, IsClosed ({x} : Set X) := by
  have hpts : ∀ x ∈ A ∩ B, IsClosed ({x} : Set X) := by
    intro x hx
    let C : IrreducibleCloseds X := ⟨A, hirr, hA⟩
    let U : IrreducibleCloseds X := ⟨univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hC : C < U := lt_of_le_of_ne (Set.subset_univ _) (fun h => hproper
      (congrArg IrreducibleCloseds.carrier h))
    have hsub : closure ({x} : Set X) ⊆ A ∩ B :=
      (hA.inter hB).closure_subset_iff.mpr (singleton_subset_iff.mpr hx)
    have hxC : closureSingleton x < C := by
      refine lt_of_le_of_ne (hsub.trans inter_subset_left) ?_
      intro he
      have hset : closure ({x} : Set X) = A := congrArg IrreducibleCloseds.carrier he
      exact hmiss (hset ▸ hsub.trans inter_subset_right)
    apply closure_subset_iff_isClosed.mp
    intro y hy
    by_contra hne
    have hyx := primeCurve_closureSingleton_lt hy hne
    have hchain : ∃ t : LTSeries (IrreducibleCloseds X), t.length = 3 :=
      ⟨(((RelSeries.singleton _ (closureSingleton y)).snoc (closureSingleton x)
        (by simpa using hyx)).snoc C (by simpa using hxC)).snoc U
        (by simpa using hC), rfl⟩
    have hbad : ((3 : ℕ) : WithBot ℕ∞) ≤ 2 := (le_krullDim_iff.mpr hchain).trans hdim
    exact (by decide : ¬ ((3 : ℕ) : WithBot ℕ∞) ≤ 2) hbad
  exact ⟨primeCurve_finite_of_all_closed (hA.inter hB) hpts, hpts⟩

/-- One closed test point in each irreducible piece of a proper closed set
meeting the given open. A closed set that misses the tests meets the
original set in only finitely many closed points on that open. -/
theorem exists_primeCurve_component_tests [JacobsonSpace X]
    (hdim : topologicalKrullDim X ≤ 2) {D U : Set X}
    (hD : IsClosed D) (hproper : D ≠ univ) (hU : IsOpen U) :
    ∃ T : Finset X, (∀ x ∈ T, x ∈ D ∩ U ∧ IsClosed ({x} : Set X)) ∧
      ∀ B : Set X, IsClosed B → (∀ x ∈ T, x ∉ B) →
        (B ∩ (D ∩ U)).Finite ∧ ∀ x ∈ B ∩ (D ∩ U), IsClosed ({x} : Set X) := by
  classical
  obtain ⟨C, hCfin, hCclosed, hCirr, hCD⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hD
  let I := {A : Set X // A ∈ C ∧ (A ∩ U).Nonempty}
  have hIfin : {A | A ∈ C ∧ (A ∩ U).Nonempty}.Finite := hCfin.subset (fun _ h => h.1)
  let _ : Fintype I := hIfin.fintype
  have htest (A : I) : ∃ x ∈ A.val ∩ U, IsClosed ({x} : Set X) :=
    primeCurve_exists_closed_point ((hCclosed A.val A.property.1).isLocallyClosed.inter
      hU.isLocallyClosed) A.property.2
  choose x hx using htest
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · intro y hy
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨hCD ▸ Set.mem_sUnion.mpr ⟨A.val, A.property.1, (hx A).1.1⟩,
      (hx A).1.2⟩, (hx A).2⟩
  · intro B hB hAvoid
    have hpiece (A : I) : (A.val ∩ B).Finite ∧
        ∀ x ∈ A.val ∩ B, IsClosed ({x} : Set X) := by
      refine primeCurve_finite_proper_cut hdim (hCclosed A.val A.property.1)
        (hCirr A.val A.property.1) ?_ hB ?_
      · intro he
        exact hproper (eq_univ_of_forall (fun y => hCD ▸ Set.mem_sUnion.mpr
          ⟨A.val, A.property.1, he.symm ▸ Set.mem_univ y⟩))
      · intro h
        exact hAvoid _ (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩) (h (hx A).1.1)
    have hsub : B ∩ (D ∩ U) ⊆ ⋃ A : I, A.val ∩ B := by
      intro y hy
      obtain ⟨A, hA, hyA⟩ := Set.mem_sUnion.mp (hCD.symm ▸ hy.2.1)
      exact Set.mem_iUnion.mpr ⟨⟨A, hA, ⟨y, hyA, hy.2.2⟩⟩, hyA, hy.1⟩
    refine ⟨(Set.finite_iUnion (fun A : I => (hpiece A).1)).subset hsub, ?_⟩
    intro y hy
    obtain ⟨A, hyA⟩ := Set.mem_iUnion.mp (hsub hy)
    exact (hpiece A).2 y hyA

end HartshorneC
