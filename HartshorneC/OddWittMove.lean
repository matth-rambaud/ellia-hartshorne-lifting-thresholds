module

public import HartshorneC.OddMatrixLift
public import HartshorneC.OddWittDescent

/-! Every projective matrix translate retains the Witt obstruction. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HartshorneC.OddGrid

theorem lift_matrix {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hn : ∀ a, f a = 0 → IsNilpotent a)
    (M : Matrix.GeneralLinearGroup (Fin 4) S) :
    ∃ N : Matrix.GeneralLinearGroup (Fin 4) R, Matrix.GeneralLinearGroup.map f N = M := by
  choose g hg using hf
  let A := M.val.map g
  have he : A.map f = M.val := by ext i j; exact hg _
  have hu : IsUnit (f A.det) := by
    rw [RingHom.map_det, show f.mapMatrix A = M.val from he]
    exact (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have hnil := hn (A.det * g b - 1) (by rw [map_sub, map_mul, hg, hb, map_one, sub_self])
  have hu' := hnil.isUnit_one_add
  rw [add_sub_cancel] at hu'
  have ha : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hu')
  exact ⟨ha.unit, Units.ext he⟩

theorem no_witt_lift_any_translate (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [PerfectRing k p] {T : Scheme} (i : T ⟶ P3 (.of k))
    (h : ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom (OddLegendre.wittReduction p k)))
    (M : Matrix.GeneralLinearGroup (Fin 4) k) :
    ¬ HasFlatEmbeddedLift (i ≫ (move (.of k) M).hom)
      (CommRingCat.ofHom (OddLegendre.wittReduction p k)) := by
  obtain ⟨N, rfl⟩ := lift_matrix (OddLegendre.wittReduction p k)
    (OddLegendre.wittReduction_surjective p k)
    (fun a ha => ⟨2, IncidenceLegendre.sq_eq_zero_of_wittReduction_eq_zero p k ha⟩) M
  exact no_lift_move (CommRingCat.ofHom (OddLegendre.wittReduction p k)) N i h

#print axioms no_witt_lift_any_translate
end HartshorneC.OddGrid
