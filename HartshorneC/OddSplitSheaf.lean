module

public import HartshorneC.OddSplitRing
public import StacksFrontier.AlgebraicGeometry.Modules.SubmoduleOpen
public import StacksFrontier.AlgebraicGeometry.Divisors.QuasicoherentIdealSheafData.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.IdealSheafDataSubmodule

/-!
# The ideal sheaf recovered from a split conormal

The preimage of a split conormal line is a quasi-coherent ideal of the
ambient lift. Its sections on affine opens are the preimages of the
corresponding conormal submodules on those opens.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Divisors
open Stacks.Algebraization (kernelSubmodule kernelSubmoduleIso)

namespace HartshorneC.OddSplit

universe u

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (K : X.IdealSheafData) {Q N : X.Modules}
  (a : (K.unitSubmodule.toSheafOfModules : X.Modules) ⟶ Q)
  (ρ : Q ⟶ N) (σ : N ⟶ Q)

/-- The kernel of the conormal quotient followed by projection along the
chosen section. -/
def preimageSubmodule :=
  kernelSubmodule (a ≫ (𝟙 Q - ρ ≫ σ))

/-- The inclusion of the preimage into the structure sheaf. -/
def preimageInclusion :
    ((preimageSubmodule K a ρ σ).toSheafOfModules : X.Modules) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  (preimageSubmodule K a ρ σ).ι ≫ K.unitSubmodule.ι

private theorem mono_preimageInclusion : Mono (preimageInclusion K a ρ σ) := by
  unfold preimageInclusion
  infer_instance

variable [Q.IsQuasicoherent]

theorem isQuasicoherent_preimageSubmodule :
    (preimageSubmodule K a ρ σ).toSheafOfModules.IsQuasicoherent := by
  let ψ := a ≫ (𝟙 Q - ρ ≫ σ)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (kernelSubmoduleIso ψ).symm (Stacks.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel ψ)

/-- The ideal sheaf of the preimage of a split subsheaf of the conormal
module, defined as a quasi-coherent submodule of the structure sheaf. -/
def conormalLiftIdeal : X.IdealSheafData := by
  let : (preimageSubmodule K a ρ σ).toSheafOfModules.IsQuasicoherent :=
    isQuasicoherent_preimageSubmodule K a ρ σ
  let J := imageSubmodule (preimageInclusion K a ρ σ)
  let : J.toSheafOfModules.IsQuasicoherent := isQuasicoherent_imageSubmodule
    (preimageInclusion K a ρ σ)
  exact idealSheafDataOfSubmodule J

/-- An element of the affine ideal as a section of its ideal subsheaf. -/
def idealSection (U : X.affineOpens) (x : K.ideal U) :
    Γ((K.unitSubmodule.toSheafOfModules : X.Modules), U.val) := by
  refine ⟨(x : Γ(X, U.val)), ?_⟩
  rw [Scheme.IdealSheafData.unitSubmodule_obj_affine]
  change (x : Γ(X, U.val)) ∈ K.ideal U
  exact x.property

omit [Q.IsQuasicoherent] in
private theorem preimageSubmodule_apply (U : X.Opens)
    (z : Γ((K.unitSubmodule.toSheafOfModules : X.Modules), U)) :
    Scheme.Modules.Hom.app (a ≫ (𝟙 Q - ρ ≫ σ)) U z =
      Scheme.Modules.Hom.app a U z - σ.app U (ρ.app U (Scheme.Modules.Hom.app a U z)) := by
  rfl

/-- On an affine open the lift ideal consists of those elements of the
ambient ideal whose conormal class lies in the image of the section. -/
theorem mem_conormalLiftIdeal_iff (hs : σ ≫ ρ = 𝟙 N) (U : X.affineOpens) (x : Γ(X, U.val)) :
    x ∈ (conormalLiftIdeal K a ρ σ).ideal U ↔
      ∃ z : Γ((K.unitSubmodule.toSheafOfModules : X.Modules), U.val),
        (z.val : Γ(X, U.val)) = x ∧
        ∃ n : Γ(N, U.val), Scheme.Modules.Hom.app a U.val z = σ.app U.val n := by
  change x ∈ (imageSubmodule (preimageInclusion K a ρ σ)).toSubmodule.obj (op U.val) ↔ _
  rw [imageSubmodule_obj _ (mono_preimageInclusion K a ρ σ)]
  constructor
  · rintro ⟨z, hz'⟩
    refine ⟨z.val, hz', ρ.app U.val (Scheme.Modules.Hom.app a U.val z.val), ?_⟩
    have hz := (mem_kernelSubmodule_iff (a ≫ (𝟙 Q - ρ ≫ σ)) U.val z.val).mp z.property
    exact sub_eq_zero.mp ((preimageSubmodule_apply K a ρ σ U.val _).symm.trans hz)
  · rintro ⟨y, rfl, n, hn⟩
    have hρ : ρ.app U.val (σ.app U.val n) = n :=
      congrArg (fun f : N ⟶ N => f.app U.val n) hs
    have hy : Scheme.Modules.Hom.app (a ≫ (𝟙 Q - ρ ≫ σ)) U.val y = 0 := by
      rw [preimageSubmodule_apply K a ρ σ, hn, hρ, sub_self]
    exact ⟨⟨y, (mem_kernelSubmodule_iff (a ≫ (𝟙 Q - ρ ≫ σ)) U.val _).mpr hy⟩, rfl⟩

#print axioms conormalLiftIdeal
#print axioms mem_conormalLiftIdeal_iff

end HartshorneC.OddSplit
