module

public import HartshorneC.OddJetCriterion
public import HartshorneC.IncidenceOddSerre
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

/-! Uniform conormal splitting for high twists with a fixed projection. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry.Scheme.Hom Stacks.ConormalSequenceRight Stacks.Divisors
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule)

namespace HartshorneC.OddSplit

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem finiteType_structureMap (R : CommRingCat) : LocallyOfFiniteType (structureMap R) := by
  rw [← projectiveModelIso_hom_structure,
    ← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  let := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R 3
  infer_instance

theorem high_split {k : Type} [Field k] {X : Scheme} [HasExt.{0} X.Modules]
    (q : X ⟶ Spec (.of k)) [IsProper q] (f : X ⟶ P3 (.of k))
    (hf : f ≫ structureMap (.of k) = q)
    (A H : X.Modules) [Stacks.Ample.IsInvertibleModule X A] [Stacks.Ample.IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p) :
    ∃ (I : X.IdealSheafData) (N : ℕ),
      (Set.Finite (SheafOfModules.supp (cokernel (projectionDifferential f (structureMap (.of k))))) →
        IsFinite (I.subschemeι ≫ q)) ∧
      ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((p * n : ℕ) : ℤ)
      ∀ [_hL : SheafOfModules.IsInvertible _ _ L] (nabla : ModuleConnection q L)
        (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (e : invertibleSheaf' D ≅ L)
        (j : D.subscheme ⟶ P3 (.of k)) [IsClosedImmersion j] (comm : D.subschemeι ≫ f = j),
        Smooth (D.subschemeι ≫ q) →
        (Scheme.Modules.pullback I.subschemeι).map
          (PinchOdd.cartierEquationDifferential q D L nabla e.symm) = 0 →
        ∃ σ : closedConormal D.subschemeι ⟶ closedConormal j,
          σ ≫ specialConormalComparison D.subschemeι j f comm = 𝟙 _ := by
  subst q
  let g := structureMap (.of k)
  have : LocallyOfFiniteType g := finiteType_structureMap _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ g)
  let d := projectionDifferential f g
  obtain ⟨hk, hc⟩ := differential_kernel_cokernel_isCoherent f (f ≫ g) g (by simp)
  have : (kernel d).IsCoherent := hk
  have : (cokernel d).IsCoherent := hc
  obtain ⟨N, hv⟩ := exists_subsingleton_ext_unit_idealTensor_twist (f ≫ g) (kernel d) A H hH p hp
  refine ⟨annihilatorIdeal (cokernel d), N, isFinite_annihilatorSupport_of_finite_support
    (f ≫ g) (cokernel d), ?_⟩
  intro n hn L hL nabla D hD e j hj comm hC hjet
  exact split_of_jets f g D L nabla e j comm hC _ le_rfl hjet (hv n hn)

#print axioms high_split

end HartshorneC.OddSplit
