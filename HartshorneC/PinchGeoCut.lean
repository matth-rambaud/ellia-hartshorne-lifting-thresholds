module

public import HartshorneC.IncidencePrimeCurveTopology

@[expose] public section

open Set Order TopologicalSpace Topology
open IrreducibleCloseds (closureSingleton)

namespace HartshorneC

variable {X : Type} [TopologicalSpace X]

/-- Every chain of irreducible closed subsets ending at the closure of a point
of the stratum has length strictly below `r`. -/
def PinchChainBound (S : Set X) (r : ℕ) : Prop :=
  ∀ x ∈ S, ∀ t : LTSeries (IrreducibleCloseds X), t.last = closureSingleton x → t.length < r

theorem PinchChainBound.mono {S T : Set X} {r : ℕ}
    (h : PinchChainBound T r) (hst : S ⊆ T) : PinchChainBound S r :=
  fun x hx => h x (hst hx)

theorem PinchChainBound.union {S T : Set X} {r : ℕ}
    (hS : PinchChainBound S r) (hT : PinchChainBound T r) : PinchChainBound (S ∪ T) r :=
  fun x hx t ht => hx.elim (fun hs => hS x hs t ht) (fun hs => hT x hs t ht)

theorem PinchChainBound.eq_empty {S : Set X} (h : PinchChainBound S 0) : S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact Nat.not_lt_zero _ (h x hx (RelSeries.singleton _ (closureSingleton x)) rfl)

/-- A finite collection of closed points detects a dimension drop on any
locally closed stratum. A closed condition that avoids these points cannot
contain an irreducible component meeting the stratum. -/
theorem pinch_exists_component_cut [NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    {D U : Set X} (hD : IsClosed D) (hU : IsOpen U) {r : ℕ}
    (hbound : PinchChainBound (D ∩ U) (r + 1)) :
    ∃ T : Finset X, (∀ x ∈ T, x ∈ D ∩ U ∧ IsClosed ({x} : Set X)) ∧
      ∀ B : Set X, IsClosed B → (∀ x ∈ T, x ∉ B) →
        PinchChainBound (B ∩ (D ∩ U)) r := by
  classical
  obtain ⟨C, hCfin, hCclosed, hCirr, hCD⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hD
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
  · intro B hB hAvoid y hy t ht
    obtain ⟨A, hAC, hyA⟩ := Set.mem_sUnion.mp (hCD ▸ hy.2.1)
    let i : I := ⟨A, hAC, ⟨y, hyA, hy.2.2⟩⟩
    let a : IrreducibleCloseds X := ⟨A, hCirr A hAC, hCclosed A hAC⟩
    obtain ⟨η, hη⟩ := QuasiSober.sober (hCirr A hAC) (hCclosed A hAC)
    have hηU : η ∈ U := by
      by_contra hn
      have hηsub : closure ({η} : Set X) ⊆ Uᶜ :=
        hU.isClosed_compl.closure_subset_iff.mpr (singleton_subset_iff.mpr hn)
      rw [isGenericPoint_def.mp hη] at hηsub
      exact hηsub hyA hy.2.2
    have hηD : η ∈ D := hCD ▸ Set.mem_sUnion.mpr ⟨A, hAC, hη.mem⟩
    have hya : closureSingleton y < a := by
      refine lt_of_le_of_ne ((hCclosed A hAC).closure_subset_iff.mpr (singleton_subset_iff.mpr hyA)) ?_
      intro he
      have hyB : closure ({y} : Set X) ⊆ B :=
        hB.closure_subset_iff.mpr (singleton_subset_iff.mpr hy.1)
      have hs : closure ({y} : Set X) = A := congrArg IrreducibleCloseds.carrier he
      exact hAvoid (x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        (hyB (hs.symm ▸ (hx i).1.1))
    have ha : a = closureSingleton η := by
      apply SetLike.coe_injective
      exact (isGenericPoint_def.mp hη).symm
    let t' := t.snoc a (ht.symm ▸ hya)
    have hlast : t'.last = closureSingleton η := by simpa [t'] using ha
    have hh := hbound η ⟨hηD, hηU⟩ t' hlast
    change t.length + 1 < r + 1 at hh
    omega

end HartshorneC
