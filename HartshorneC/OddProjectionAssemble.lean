module
public import HartshorneC.OddProjectionSupply
public import HartshorneC.DivisorOddDerivativeRankBase
public import HartshorneC.OddProjectionBoundary

/-! The selected projection has only simple ramification. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.Bertini
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem pencil_supply (k : Type) [Field k] [IsAlgClosed k] : PencilSupply k := by
  intro X hi hn f hp hs L hL hcoh ha s₀ s₁ x₀ hx₀ h₀ h₁ hgen hc₀ hc₁ hcut hjet₀ hfixed hjets h₂
  obtain ⟨Z,U,hU,hsm,v,w,hsmY,hσ,hZ,hr,hfin,hfib,hxun,hzun,hbase,hdY,hC,hE⟩ :=
    exists_projection_sections_for_pencil f ha s₀ s₁ x₀ hx₀ h₀ h₁ hgen hcut hjet₀ hfixed hjets h₂
  let σ : Fin 4 → Γ(L,⊤) := Fin.cons s₀ ![s₁,v.val,w.val]
  let F := projectionOfSections f σ hσ
  let D := pointVanishingProjectionFamily f L x₀
  let : IsFinite F := hfin
  let : LocallyOfFiniteType F := inferInstance
  refine ⟨σ,hσ,x₀,hx₀,hfin,hxun,hfib,?_⟩
  intro x hx
  change SimpleAt F x
  by_cases hu : x ∈ U
  · exact simpleAt_interior f x₀ s₀ s₁ U hU (pencil f s₀ s₁ U hU) rfl
      (lineMap_over (U.ι ≫ f) _).symm v w hσ hE x hu
  apply simpleAt_of_unramified F x
  by_cases ht : x ∈ nvOpen L s₀
  · have hm : x ∈ Z ∪ {x₀} := by
      by_contra h
      exact hu (show x ∈ (U : Set X) by rw [hr]; exact ⟨ht,h⟩)
    rcases hm with hz|rfl
    · exact hzun x hz
    · exact hxun
  by_cases hs' : x ∈ nvOpen L s₁
  · exact @boundary_explicit D _ _ hp.toLocallyOfFiniteType
      s₀ s₁ v w s₀ s₁ rfl rfl hsmY hσ (inferInstanceAs (LocallyOfFiniteType F)) hdY x hx ht hs'
  have hz (t : Γ(L,⊤)) (ht : x ∉ nvOpen L t) : x ∈ (zeroScheme X L t).support := by
    rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
    exact of_not_not fun h => ht ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L t x).mpr h)
  have hv := hbase x (by rw [Scheme.IdealSheafData.support_sup]; exact ⟨hz s₀ ht,hz s₁ hs'⟩)
  exact unramifiedAt_projectionOfSections_of_transverse_base f σ hσ x 2 hv
    ⟨0,by decide⟩ ⟨1,by decide⟩ (hz s₀ ht) (hz s₁ hs') hcut

#print axioms pencil_supply
end HartshorneC.OddSplit
