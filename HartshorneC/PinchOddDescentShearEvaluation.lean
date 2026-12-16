module

public import HartshorneC.PinchOddDescentCentreFrob
public import HartshorneC.WittCoverRows
public import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.CanonicalBasis

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpaceOfModule
open Stacks.AlgebraicGeometry.ProjEulerSequence
open Stacks.ProjectiveCohomology Stacks.LinearSystemScheme
open HartshorneC.WittCurve

namespace HartshorneC.OddGrid

set_option backward.isDefEq.respectTransparency false

/-- A normalized functional gives the coordinate row obtained by
identifying the global sections of the coefficient point with its field. -/
def shearCoordinateRow {k : Type} [Field k] (f : Module.Dual k (Fin 4 → k)) :
    Fin 4 → Γ(Spec (.of k), ⊤) :=
  fun i => (Scheme.ΓSpecIso (.of k)).inv (shearCoord k f i)

private theorem shearCoordinateRow_pivot {k : Type} [Field k]
    (f : Module.Dual k (Fin 4 → k)) (j : Fin 4) (hj : shearCoord k f j = 1) :
    shearCoordinateRow f j = 1 := by
  simp [shearCoordinateRow, hj]

/-- Pullback of a projective chart ratio along a normalized geometric
coordinate row gives the corresponding normalized coordinate. -/
theorem shearCoordinateRow_ratio {k : Type} [Field k]
    (f : Module.Dual k (Fin 4 → k)) (j l : Fin 4) (hj : shearCoord k f j = 1) :
    let c := shearCoordinateRow f
    let hc : IsUnit (c j) := by
      change IsUnit (shearCoordinateRow f j)
      rw [shearCoordinateRow_pivot f j hj]
      exact isUnit_one
    let q := projectiveMapOfCoordinateRow (𝟙 (Spec (.of k))) c hc
    ∃ hU : (⊤ : (Spec (.of k)).Opens) ≤ q ⁻¹ᵁ wittCoordinateOpen k j,
      (q.appLE _ _ hU).hom (chartFracSection k 3 j l) = c l := by
  dsimp only
  let c := shearCoordinateRow f
  have hcp : c j = 1 := shearCoordinateRow_pivot f j hj
  have hc : IsUnit (c j) := hcp.symm ▸ isUnit_one
  let q := projectiveMapOfCoordinateRow (𝟙 (Spec (.of k))) c hc
  have hU : (⊤ : (Spec (.of k)).Opens) ≤ q ⁻¹ᵁ wittCoordinateOpen k j := by
    change ⊤ ≤ (projectiveMapOfCoordinateRow (𝟙 (Spec (.of k))) c hc) ⁻¹ᵁ wittCoordinateOpen k j
    rw [projectiveMapOfCoordinateRow_preimage_chart, Scheme.basicOpen_of_isUnit _ hc]
  refine ⟨hU, ?_⟩
  have he := projectiveMapOfCoordinateRow_ratio_mul (𝟙 (Spec (.of k))) c hc j l hU
  have hid : (Spec (.of k)).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (.of k)).Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show (homOfLE (le_top : (⊤ : (Spec (.of k)).Opens) ≤ ⊤)).op =
      𝟙 (op (⊤ : (Spec (.of k)).Opens)) from Subsingleton.elim _ _]
    exact (Spec (.of k)).presheaf.map_id _
  rw [hid, CommRingCat.hom_id, RingHom.id_apply, RingHom.id_apply, hcp, mul_one] at he
  exact he

/-- The projective point of a normalized coordinate row represents the
closed point cut out by the corresponding functional. -/
theorem shearCoordinateRow_point {k : Type} [Field k] [IsAlgClosed k]
    (f : Module.Dual k (Fin 4 → k)) (hf : f ≠ 0) (j : Fin 4)
    (hu : IsUnit (shearCoordinateRow f j)) :
    projectiveMapOfCoordinateRow (𝟙 (Spec (.of k))) (shearCoordinateRow f) hu ≫
      (projectiveSpaceOfModuleIsoProjMvPolynomial (coordinateBasis k 3)).inv =
        pointOfClosedPoint (projectiveSpaceOfModuleToSpec k (Fin 4 → k))
          (linearFunctionalPoint k _ f hf) (linearFunctionalPoint_isClosed k _ f hf) := by
  let c := shearCoordinateRow f
  have hc : Ideal.span (Set.range c) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self j)) hu
  have hcoord (a : Fin 4) : c a = (Scheme.ΓSpecIso (.of k)).inv (f ((coordinateBasis k 3) a)) := by
    have hb : (coordinateBasis k 3) a = Pi.single a 1 := by
      funext b
      simp [Pi.basisFun_apply]
    rw [hb]
    rfl
  exact coordMor_comp_inv_eq_pointOfClosedPoint k (coordinateBasis k 3) f hf c hc hcoord

#print axioms shearCoordinateRow_ratio
#print axioms shearCoordinateRow_point

end HartshorneC.OddGrid
