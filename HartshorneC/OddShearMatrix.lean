module

public import HartshorneC.OddWittMove
public import HartshorneC.OddDisjointTranslate
import Mathlib.Tactic.FinCases

/-! The four-parameter shear group acting on projective three-space. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Matrix
namespace HartshorneC.OddGrid

variable {k : Type} [Field k]

def block (x : Fin 4 → k) : Matrix (Fin 4) (Fin 4) k :=
  !![1, 0, 0, 0; 0, 1, 0, 0; x 0, x 1, 1, 0; x 2, x 3, 0, 1]

theorem block_mul (x y : Fin 4 → k) : block x * block y = block (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, block, add_comm]

theorem block_zero : block (0 : Fin 4 → k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

def shearGL (x : Fin 4 → k) : Matrix.GeneralLinearGroup (Fin 4) k :=
  ⟨block x, block (-x), by rw [block_mul, add_neg_cancel, block_zero],
    by rw [block_mul, neg_add_cancel, block_zero]⟩

theorem shearGL_sub (x y : Fin 4 → k) :
    (shearGL x)⁻¹ * shearGL y = shearGL (y - x) := by
  apply Units.ext
  change block (-x) * block y = block (y - x)
  rw [block_mul, add_comm, sub_eq_add_neg]

theorem shearGL_map (f : k →+* k) (x : Fin 4 → k) :
    Matrix.GeneralLinearGroup.map f (shearGL x) = shearGL (fun i => f (x i)) := by
  apply Units.ext
  change f.mapMatrix (block x) = block (fun i => f (x i))
  rw [show f.mapMatrix (block x) = (block x).map f from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

def pointAction {X : Scheme} (e : X ≅ X) : (X : Type) ≃ (X : Type) where
  toFun := e.hom
  invFun := e.inv
  left_inv z := by change (e.hom ≫ e.inv) z = z; rw [Iso.hom_inv_id]; rfl
  right_inv z := by change (e.inv ≫ e.hom) z = z; rw [Iso.inv_hom_id]; rfl

theorem pointAction_comp {X : Scheme} (a b c : X ≅ X)
    (h : b.hom ≫ a.inv = c.hom) (z : X) :
    (pointAction a).symm (pointAction b z) = pointAction c z :=
  congrArg (fun u : X ⟶ X => u z) h

def shearAction (x : Fin 4 → k) := pointAction (move (.of k) (shearGL x))

theorem conj_sub {G : Type} [Group G] {X Y : Scheme} (e : X ≅ Y)
    (ρ : G →* Aut Y) (x y : G) :
    (e ≪≫ (ρ y).asIso ≪≫ e.symm).hom ≫ (e ≪≫ (ρ x).asIso ≪≫ e.symm).inv =
      (e ≪≫ (ρ (x⁻¹ * y)).asIso ≪≫ e.symm).hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, map_mul, map_inv]
  rfl

theorem shearAction_sub (x y : Fin 4 → k) (z : P3 (.of k)) :
    (shearAction x).symm (shearAction y z) = shearAction (y - x) z := by
  unfold shearAction
  rw [← shearGL_sub]
  exact pointAction_comp _ _ _ (conj_sub (spaceIso (.of k))
    (projectiveSpaceMatrixToAut k 3) (shearGL x) (shearGL y)) z

#print axioms shearAction_sub
end HartshorneC.OddGrid
