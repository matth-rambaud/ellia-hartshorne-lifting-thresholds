module

public import HartshorneC.PinchSurfaceCartierTwist
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniImmersionCondition
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors Stacks.Bertini Stacks.ProjectiveFromSections Stacks.Ample

namespace HartshorneC

variable {k : Type} [Field k] {X : Scheme}

/-- The linear system of a finite family of sections in its coordinate basis. -/
abbrev curveFamily (p : X ⟶ Spec (.of k)) {M : X.Modules} [IsInvertibleModule X M]
    {n : ℕ} (s : Fin (n + 1) → Γ(M, ⊤)) : FamilyDivisors where
  k := k
  V := Fin (n + 1) → k
  X := X
  toBase := p
  L := M
  isInvertible := ‹IsInvertibleModule X M›
  ψ := Fintype.linearCombination k (M := globalSections k p M) s
  basis := (Pi.basisFun k (Fin (n + 1))).reindex (finCongr (Module.finrank_fin_fun k).symm)

/-- A standard basis vector gives its specified generating section. -/
theorem curveFamily_section_single (p : X ⟶ Spec (.of k))
    {M : X.Modules} [IsInvertibleModule X M] {n : ℕ} (s : Fin (n + 1) → Γ(M, ⊤))
    (j : Fin (n + 1)) : (curveFamily p s).sectionOf (Pi.single j 1) = s j := by
  classical
  have h := Fintype.linearCombination_apply_single (R := k) (M := globalSections k p M) s j (1 : k)
  exact h.trans (one_smul k _)

/-- The entire linear system generates if its chosen family generates. -/
theorem curveFamily_generates (p : X ⟶ Spec (.of k))
    {M : X.Modules} [IsInvertibleModule X M] {n : ℕ} {s : Fin (n + 1) → Γ(M, ⊤)}
    (hs : GeneratesStalks s) : (curveFamily p s).Generates := by
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨j, hj⟩ := exists_mem_nvCover_of_generatesStalks _ hs x
  refine ⟨Pi.single j 1, ?_⟩
  change x ∈ nvOpen M ((curveFamily p s).sectionOf (Pi.single j 1))
  rw [curveFamily_section_single]
  exact hj

/-- The immersion pinned by the chosen coordinates verifies the Bertini
immersion condition in every basis. -/
theorem curveFamily_immersive (p : X ⟶ Spec (.of k))
    {M : X.Modules} [IsInvertibleModule X M] {n : ℕ} {s : Fin (n + 1) → Γ(M, ⊤)}
    (hs : GeneratesStalks s) (himm : IsImmersion (toProjectiveSpaceOver s hs p))
    (m : ℕ) (b : Module.Basis (Fin (m + 1)) k (Fin (n + 1) → k)) :
    (curveFamily p s).IsImmersive b ((curveFamily p s).generatesBy_basis
      (curveFamily_generates p hs) b) := by
  let D := curveFamily p s
  let b₀ := Pi.basisFun k (Fin (n + 1))
  have key (t : Fin (n + 1) → Γ(M, ⊤)) (ht : GeneratesStalks t) (hts : t = s) :
      IsImmersion (toProjectiveSpaceOver t ht p) := by
    subst t
    exact himm
  have he : (fun j => D.sectionOf (b₀ j)) = s := by
    funext j
    rw [show b₀ j = Pi.single j 1 from Pi.basisFun_apply _ _ _]
    exact curveFamily_section_single p s j
  have h₀ : D.IsImmersive b₀ (D.generatesBy_basis (curveFamily_generates p hs) b₀) := by
    exact (D.isImmersive_iff_isImmersion_toProjectiveSpaceOver _ _).mpr (key _ _ he)
  exact ((D.isImmersive_congr_basis' b₀ b _ _).mp h₀)

end HartshorneC
