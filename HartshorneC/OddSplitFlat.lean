module

public import HartshorneC.OddSplitRing
public import StacksFrontier.RingTheory.Flat.FlatteningStageStep

/-!
# Flatness supplies the intersection identity for the ambient cut

An ideal defining a flat quotient meets the extended reduction ideal in
the product of those two ideals.
-/

@[expose] public noncomputable section

namespace HartshorneC.OddSplit

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem inf_map_eq_mul_of_flat_quotient (P : Ideal R) (J : Ideal A)
    [Module.Flat R (A ⧸ J)] :
    J ⊓ P.map (algebraMap R A) = J * P.map (algebraMap R A) := by
  let ι := J.subtype.restrictScalars R
  let π := J.mkQ.restrictScalars R
  have hex : Function.Exact ι π := by
    intro x
    change J.mkQ x = 0 ↔ x ∈ Set.range J.subtype
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  apply le_antisymm ?_ (le_inf Ideal.mul_le_left Ideal.mul_le_right)
  intro x hx
  let y : J := ⟨x, hx.1⟩
  have hy : ι y ∈ P • (⊤ : Submodule R A) := by
    rw [Ideal.smul_top_eq_map]
    exact hx.2
  have hm := Module.mem_smul_top_of_flat_cokernel P ι π
    (Submodule.injective_subtype J) (Submodule.mkQ_surjective J) hex y hy
  rw [← Submodule.restrictScalars_top R A J, ← Ideal.smul_restrictScalars] at hm
  have hm' : y ∈ P.map (algebraMap R A) • (⊤ : Submodule A J) := hm
  rw [Submodule.mem_smul_top_iff, Ideal.smul_eq_mul, mul_comm] at hm'
  exact hm'

#print axioms inf_map_eq_mul_of_flat_quotient

end HartshorneC.OddSplit
