module

public import HartshorneC.DivisorUniformNodeFrames
public import Mathlib.AlgebraicGeometry.AffineScheme

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.BranchSheaf

universe u

/-- A residue map compatible with a framed rational node is already
surjective on the global sections of the node scheme. -/
theorem FramedNode.surjective_global_residue {X Z : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (.of k)} {A B M : X.Modules} {a : A ⟶ M} {b : B ⟶ M}
    (j : Z ⟶ X) (z : Z) (fr : FramedNode p a b (j z))
    (ψ : Z.presheaf.stalk z →+* k) (hψ : ψ.comp (j.stalkMap z).hom = fr.residue) :
    Function.Surjective (ψ.comp (Z.presheaf.germ ⊤ z trivial).hom) := by
  intro r
  let rX := (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom r)
  refine ⟨j.appTop rX, ?_⟩
  have he := j.germ_stalkMap_apply ⊤ z trivial rX
  change (j.stalkMap z).hom ((X.presheaf.germ ⊤ (j z) trivial).hom rX) =
    (Z.presheaf.germ ⊤ z trivial).hom (j.appTop rX) at he
  exact ((congrArg ψ he).symm.trans
    ((congrArg (fun f => f ((X.presheaf.germ ⊤ (j z) trivial).hom rX)) hψ).trans
      (fr.residueOnBase r)))

/-- Different rational points of an affine scheme determine different
kernels on its ring of global functions. -/
theorem injective_global_residue_kernels {Z : Scheme.{u}} [IsAffine Z]
    {k : Type u} [Field k] {ι : Type u} (z : ι → Z) (hz : Function.Injective z)
    (ψ : ∀ i, Z.presheaf.stalk (z i) →+* k)
    (hψ : ∀ i, Function.Surjective ((ψ i).comp (Z.presheaf.germ ⊤ (z i) trivial).hom)) :
    Function.Injective fun i => RingHom.ker ((ψ i).comp (Z.presheaf.germ ⊤ (z i) trivial).hom) := by
  have hI (i : ι) : RingHom.ker ((ψ i).comp (Z.presheaf.germ ⊤ (z i) trivial).hom) =
      (Z.toSpecΓ (z i)).asIdeal := by
    have hs : Function.Surjective (ψ i) := fun r =>
      let ⟨x, hx⟩ := hψ i r
      ⟨(Z.presheaf.germ ⊤ (z i) trivial).hom x, hx⟩
    rw [← RingHom.comap_ker,
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (ψ i) hs), Scheme.toSpecΓ_apply]
    rfl
  intro i i' h
  apply hz
  have he : Function.LeftInverse Z.isoSpec.inv Z.toSpecΓ := fun x =>
    congrArg (fun (t : Z ⟶ Z) => t x) Z.isoSpec.hom_inv_id
  exact he.injective (PrimeSpectrum.ext ((hI i).symm.trans (h.trans (hI i'))))

end HartshorneC.BranchSheaf
