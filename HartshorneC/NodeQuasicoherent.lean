module

public import HartshorneC.NodeDimensions
public import StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HartshorneC.BranchSheaf

universe u

variable {X : Scheme.{u}} {A B M : X.Modules}

theorem node_quasicoherent (a : A ⟶ M) (b : B ⟶ M)
    [hA : A.IsQuasicoherent] [hB : B.IsQuasicoherent] [M.IsQuasicoherent] :
    (node a b).IsQuasicoherent := by
  have : (A ⊞ B).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod A B hA hB
  exact Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel (biprod.desc a b)

end HartshorneC.BranchSheaf
