module

public import HartshorneC.FullPrimeCurveJets
public import StacksFrontier.AlgebraicGeometry.RelativeDifferentialStalkMap.Scheme
public import Mathlib.RingTheory.TensorProduct.Free

/-! Read relative jets in a local basis of the sheaf of differentials. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace IsLocalRing
open Stacks.RelativeDifferentialStalkMap
open scoped TensorProduct

namespace HartshorneC.Full

instance relativeJetTarget_module {X Y : Scheme} (f : X ⟶ Y) (x : X) :
    Module (ResidueField (X.presheaf.stalk x)) (RelativeJetTarget f x) := by
  let A := X.presheaf.stalk x
  let B := Y.presheaf.stalk (f x)
  let : Algebra B A := (f.stalkMap x).hom.toAlgebra
  change Module (ResidueField A) (PrimeCurveLocalJet.Target B A)
  infer_instance

/-- A rank-two basis of relative differentials on an open subset together
with its compatible stalk bases. -/
structure DifferentialFrame {X Y : Scheme} (f : X ⟶ Y) (U : X.Opens) where
  basis : Module.Basis (Fin 2) Γ(X, U) Γ(f.relativeDifferentials, U)
  stalkBasis : ∀ x : U, Module.Basis (Fin 2) (X.presheaf.stalk x.val)
    (f.relativeDifferentials.presheaf.stalk x.val)
  repr_germ : ∀ (x : U) (s : Γ(f.relativeDifferentials, U)) (j : Fin 2),
    (stalkBasis x).repr ((f.relativeDifferentials.presheaf.germ U x.val x.property).hom s) j =
      (X.presheaf.germ U x.val x.property).hom (basis.repr s j)

namespace DifferentialFrame

variable {X Y : Scheme} {f : X ⟶ Y} {U : X.Opens} (F : DifferentialFrame f U) (x : U)

/-- The relative differential stalk in the local algebra used by `relativeJet`. -/
def differentialStalkEquiv {X Y : Scheme} (f : X ⟶ Y) (x : X) :
    letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    f.relativeDifferentials.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      Ω[X.presheaf.stalk x⁄Y.presheaf.stalk (f x)] := by
  classical
  exact relativeDifferentialsStalkKaehlerEquiv f x

/-- Extension of the stalk basis to the fibre of relative differentials,
after the identification with relative Kähler differentials. -/
def differentialFiberBasis :
    letI : Algebra (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) :=
      (f.stalkMap x.val).hom.toAlgebra
    Module.Basis (Fin 2) (ResidueField (X.presheaf.stalk x.val))
      (ResidueField (X.presheaf.stalk x.val) ⊗[X.presheaf.stalk x.val]
        Ω[X.presheaf.stalk x.val⁄Y.presheaf.stalk (f x.val)]) := by
  classical
  letI : Algebra (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) :=
    (f.stalkMap x.val).hom.toAlgebra
  exact Algebra.TensorProduct.basis (ResidueField (X.presheaf.stalk x.val))
    ((F.stalkBasis x).map (differentialStalkEquiv f x.val))

/-- The value and the two components of a first jet in the chosen frame. -/
def jetEquiv :
    letI : Algebra (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) :=
      (f.stalkMap x.val).hom.toAlgebra
    RelativeJetTarget f x.val ≃ₗ[ResidueField (X.presheaf.stalk x.val)] (Fin 3 → ResidueField (X.presheaf.stalk x.val)) :=
  letI : Algebra (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) :=
    (f.stalkMap x.val).hom.toAlgebra
  (LinearEquiv.prodCongr (LinearEquiv.refl _ _) (F.differentialFiberBasis x).equivFun).trans
    (Fin.consLinearEquiv (ResidueField (X.presheaf.stalk x.val)) (fun _ => ResidueField (X.presheaf.stalk x.val)))

/-- For a function on the chart, the jet of its germ is read by evaluating
the function and the local coordinates of its universal differential. -/
theorem jetEquiv_relativeJet_germ (a : Γ(X, U)) :
    F.jetEquiv x (relativeJet f x.val ((X.presheaf.germ U x.val x.property).hom a)) =
      (Fin.cons (α := fun _ : Fin 3 => ResidueField (X.presheaf.stalk x.val))) ((X.residue x.val).hom ((X.presheaf.germ U x.val x.property).hom a)) (fun j =>
        (X.residue x.val).hom ((X.presheaf.germ U x.val x.property).hom
          (F.basis.repr ((f.universalRelativeDerivation).d a) j))) := by
  classical
  let : Algebra (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) :=
    (f.stalkMap x.val).hom.toAlgebra
  let g := (X.presheaf.germ U x.val x.property).hom a
  let E := differentialStalkEquiv f x.val
  let δ := (f.relativeDifferentials.presheaf.germ U x.val x.property).hom
    ((f.universalRelativeDerivation).d a)
  have hE : E δ = KaehlerDifferential.D (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) g :=
    relativeDifferentialsStalkKaehlerEquiv_germ_d f x.val
      (OrderDual.toDual (⟨U, x.property⟩ : OpenNhds x.val)) a
  apply congrArg ((Fin.cons (α := fun _ : Fin 3 => ResidueField (X.presheaf.stalk x.val))) ((X.residue x.val).hom g))
  funext j
  change (F.differentialFiberBasis x).equivFun (_ ⊗ₜ _) j = _
  let B := (F.stalkBasis x).map E
  change (Algebra.TensorProduct.basis (ResidueField (X.presheaf.stalk x.val)) B).equivFun
    (1 ⊗ₜ KaehlerDifferential.D (Y.presheaf.stalk (f x.val)) (X.presheaf.stalk x.val) g) j = _
  rw [← hE, Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul]
  simp only [one_smul, Finsupp.mapRange_apply, B, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact congrArg (X.residue x.val).hom (F.repr_germ x ((f.universalRelativeDerivation).d a) j)

end DifferentialFrame

#print axioms DifferentialFrame.jetEquiv_relativeJet_germ

end HartshorneC.Full
