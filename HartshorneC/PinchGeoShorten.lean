module

public import HartshorneC.PinchGeoCut

@[expose] public section

open Set TopologicalSpace

namespace HartshorneC

variable {X : Type} [TopologicalSpace X]

/-- Finitely many locally closed strata can be cut at once. The same test
set works for every closed condition that avoids it. -/
theorem pinch_exists_simultaneous_component_cut
    [NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    {J : Type} [Fintype J] (D U : J → Set X) (b : J → ℕ)
    (hD : ∀ j, IsClosed (D j)) (hU : ∀ j, IsOpen (U j))
    (hbound : ∀ j, PinchChainBound (D j ∩ U j) (b j + 1)) :
    ∃ T : Finset X, (∀ x ∈ T, IsClosed ({x} : Set X)) ∧
      ∀ B : Set X, IsClosed B → (∀ x ∈ T, x ∉ B) →
        ∀ j, PinchChainBound (B ∩ (D j ∩ U j)) (b j) := by
  classical
  choose T hT using fun j => pinch_exists_component_cut (hD j) (hU j) (hbound j)
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact ((hT j).1 x hj).2
  · intro B hB hAvoid j
    exact (hT j).2 B hB fun x hx =>
      hAvoid x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)

theorem PinchChainBound.mono_bound {S : Set X} {r s : ℕ}
    (h : PinchChainBound S r) (hrs : r ≤ s) : PinchChainBound S s :=
  fun x hx t ht => (h x hx t ht).trans_le hrs

/-- The rank loss in a shortening is controlled by the indices with vanishing
first weight. An extra loss can occur only where a second weight also vanishes,
or where the original rank already drops with all first weights nonzero. -/
theorem pinch_chainBound_of_shortening {ι : Type}
    (rank next : X → ℕ) (zeros : X → Finset ι) (S extra : Set X)
    (hbase : ∀ r, PinchChainBound {x | rank x = r} r)
    (hzero : ∀ r (I : Finset ι),
      PinchChainBound {x | rank x = r ∧ zeros x = I} (r - I.card))
    (hextra : ∀ r (I : Finset ι), I.Nonempty →
      PinchChainBound {x | rank x = r ∧ zeros x = I ∧ x ∈ extra} (r - I.card - 1))
    (hempty : ∀ r,
      PinchChainBound {x | x ∈ S ∧ rank x = r ∧ zeros x = ∅ ∧ next x < r} (r - 1))
    (hloss : ∀ x, rank x ≤ next x + (zeros x).card + 1)
    (hloss' : ∀ x ∉ extra, rank x ≤ next x + (zeros x).card) :
    ∀ r, PinchChainBound {x | x ∈ S ∧ next x = r} r := by
  intro r x hx t ht
  obtain ⟨hxS, hx⟩ := hx
  change next x = r at hx
  by_cases hI : (zeros x).Nonempty
  · by_cases he : x ∈ extra
    · have h := hextra (rank x) (zeros x) hI x ⟨rfl, rfl, he⟩ t ht
      have hh := hloss x
      omega
    · have h := hzero (rank x) (zeros x) x ⟨rfl, rfl⟩ t ht
      have hh := hloss' x he
      omega
  · have hI₀ : zeros x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    by_cases hlt : next x < rank x
    · have h := hempty (rank x) x ⟨hxS, rfl, hI₀, hlt⟩ t ht
      have hh := hloss x
      rw [hI₀, Finset.card_empty] at hh
      omega
    · exact (hbase (rank x) x rfl t ht).trans_le (hx ▸ Nat.le_of_not_gt hlt)

#print axioms pinch_chainBound_of_shortening

end HartshorneC
