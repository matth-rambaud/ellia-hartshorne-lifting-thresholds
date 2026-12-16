module

public import HartshorneC.OddSplitConormal
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.ClosedUnionExactSequence

/-!
# Descent of a section of reduction from affine kernels

If the map from the ideal of a flat lift onto the special conormal
is surjective on affine sections, its map to the larger conormal
descends as soon as it kills the kernels over the same affine opens.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- A factorization checked on each affine kernel descends to a global
section of the comparison map. -/
theorem exists_section_of_affine_factorization {X : Scheme.{u}} {J N Q : X.Modules}
    (u : J ⟶ N) (v : J ⟶ Q) (ρ : Q ⟶ N) (hcomp : v ≫ ρ = u)
    (hu : ∀ U : X.affineOpens, Function.Surjective (u.app U.val))
    (hker : ∀ (U : X.affineOpens) (x : Γ(J, U.val)),
      u.app U.val x = 0 → v.app U.val x = 0) :
    ∃ σ : N ⟶ Q, u ≫ σ = v ∧ σ ≫ ρ = 𝟙 N := by
  have : Epi u := by
    constructor
    intro T a b hab
    apply sub_eq_zero.mp
    apply Scheme.IdealSheafData.hom_eq_zero_of_app_affineOpens
    intro U x
    obtain ⟨y, rfl⟩ := hu U x
    have h := congrArg (fun m : J ⟶ T => m.app U.val y) hab
    change a.app U.val (u.app U.val y) = b.app U.val (u.app U.val y) at h
    exact sub_eq_zero.mpr h
  have hv : kernel.ι u ≫ v = 0 := by
    apply Scheme.IdealSheafData.hom_eq_zero_of_app_affineOpens
    intro U x
    apply hker U ((kernel.ι u).app U.val x)
    exact congrArg (fun m : kernel u ⟶ N => m.app U.val x) (kernel.condition u)
  let σ : N ⟶ Q := Abelian.epiDesc u v hv
  have hσ : u ≫ σ = v := Abelian.comp_epiDesc u v hv
  refine ⟨σ, hσ, (cancel_epi u).mp ?_⟩
  rw [← Category.assoc, hσ, hcomp, Category.comp_id]

#print axioms exists_section_of_affine_factorization

end HartshorneC.OddSplit
