module

public import HartshorneC.PinchGeoJetRecursion
public import Mathlib.Topology.NoetherianSpace

@[expose] public noncomputable section

open Set TopologicalSpace

namespace HartshorneC.PinchWeightedJets

variable {p : ℕ} {X : Type} [TopologicalSpace X] [NoetherianSpace X] {κ V : X → Type}
    [∀ x, Field (κ x)] [∀ x, AddCommGroup (V x)] [∀ x, Module (κ x) (V x)]
    [∀ x, FiniteDimensional (κ x) (V x)] (P : PinchWeightedJets p X κ V)

/-- Pointwise finite jet families meeting rank two everywhere and rank four
off a given subset can be combined into a single finite family. -/
theorem exists_globalRankFamily (Y : Set X)
    (closedRank : ∀ {n} (g : Fin n → P.WeightedForm) r,
      IsClosed {x | Module.finrank (κ x) (P.span g x) ≤ r})
    (hloc : ∀ x : X, ∃ (n : ℕ) (g : Fin n → P.WeightedForm),
      2 ≤ Module.finrank (κ x) (P.span g x) ∧
        (x ∉ Y → 4 ≤ Module.finrank (κ x) (P.span g x))) :
    ∃ (n : ℕ) (g : Fin n → P.WeightedForm), ∀ x,
      2 ≤ Module.finrank (κ x) (P.span g x) ∧
        (x ∉ Y → 4 ≤ Module.finrank (κ x) (P.span g x)) := by
  classical
  choose n g h₂ h₄ using hloc
  let U (r : ℕ) (y : X) : Set X := {x | r + 1 ≤ Module.finrank (κ x) (P.span (g y) x)}
  have hU (r : ℕ) (y : X) : IsOpen (U r y) := by
    convert (closedRank (g y) r).isOpen_compl using 1
    ext x
    change (r + 1 ≤ Module.finrank (κ x) (P.span (g y) x)) ↔
      ¬ Module.finrank (κ x) (P.span (g y) x) ≤ r
    omega
  obtain ⟨T₂, hT₂⟩ := (NoetherianSpace.isCompact (univ : Set X)).elim_finite_subcover
    (U 1) (hU 1) (fun x _ => mem_iUnion.mpr ⟨x, h₂ x⟩)
  obtain ⟨T₄, hT₄⟩ := (NoetherianSpace.isCompact Yᶜ).elim_finite_subcover
    (U 3) (hU 3) (fun x hx => mem_iUnion.mpr ⟨x, h₄ x hx⟩)
  let T := T₂ ∪ T₄
  let I := Σ y : T, Fin (n y.val)
  let e := Fintype.equivFin I
  let G (j : Fin (Fintype.card I)) : P.WeightedForm :=
    let a := e.symm j
    g a.1.val a.2
  have hle (x y : X) (hy : y ∈ T) : P.span (g y) x ≤ P.span G x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let a : I := ⟨⟨y, hy⟩, j⟩
    refine Submodule.subset_span ⟨e a, ?_⟩
    dsimp only [G]
    rw [e.symm_apply_apply]
  refine ⟨Fintype.card I, G, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (hT₂ (mem_univ x))
    exact hx.trans (Submodule.finrank_mono (hle x y (Finset.mem_union.mpr (Or.inl hy))))
  · intro hxY
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (hT₄ hxY)
    exact hx.trans (Submodule.finrank_mono (hle x y (Finset.mem_union.mpr (Or.inr hy))))

end HartshorneC.PinchWeightedJets
