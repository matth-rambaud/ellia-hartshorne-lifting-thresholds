module

public import HartshorneC.FullPrimeCurveJets
public import StacksFrontier.AlgebraicGeometry.Modules.FreeSections
public import StacksFrontier.AlgebraicGeometry.Modules.RestrictFree
public import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-! Sections and stalks of a finite free module on an affine neighbourhood. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.ModuleStalkSpecialization

namespace HartshorneC.Full

def basisOfSemilinear {R A M N : Type} [CommRing R] [CommRing A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N]
    {r : ℕ} (σ : R ≃+* A) (τ : M ≃+ N)
    (hτ : ∀ a s, τ (a • s) = σ a • τ s) (b : Module.Basis (Fin r) R M) :
    Module.Basis (Fin r) A N := Module.Basis.ofEquivFun
  { toFun := fun s j => σ (b.equivFun (τ.symm s) j)
    invFun := fun c => τ (b.equivFun.symm fun j => σ.symm (c j))
    map_add' := fun s t => by ext j; simp
    map_smul' := fun a s => by
      have he : τ.symm (a • s) = σ.symm a • τ.symm s := by
        apply τ.injective
        rw [τ.apply_symm_apply, hτ, σ.apply_symm_apply, τ.apply_symm_apply]
      funext j
      simp only [he, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        map_mul, RingEquiv.apply_symm_apply]
    left_inv := fun s => by
      simp only [σ.symm_apply_apply]
      rw [show (fun j => b.equivFun (τ.symm s) j) = b.equivFun (τ.symm s) from rfl,
        LinearEquiv.symm_apply_apply, τ.apply_symm_apply]
    right_inv := fun c => by
      funext j
      change σ (b.equivFun (τ.symm (τ (b.equivFun.symm fun i => σ.symm (c i)))) j) = c j
      rw [τ.symm_apply_apply, LinearEquiv.apply_symm_apply, σ.apply_symm_apply] }

/-- A rank-`r` free trivialization on an affine open induces an ordinary
basis of the module of sections over that open. -/
def affineSectionBasisOfIsoFree {X : Scheme} (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    {r : ℕ} (e : F.restrict U.ι ≅ Scheme.Modules.free U.toScheme (Fin r)) :
    Module.Basis (Fin r) Γ(X, U) Γ(F, U) := by
  have : IsAffine U.toScheme := hU
  let E : Γ(F.restrict U.ι, ⊤) ≃ₗ[Γ(U.toScheme, ⊤)]
      Γ(Scheme.Modules.free U.toScheme (Fin r), ⊤) := LinearEquiv.ofBijective
    { toFun := e.hom.app ⊤
      map_add' := map_add _
      map_smul' := Scheme.Modules.Hom.app_smul e.hom }
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))
  let b := (Finsupp.basisSingleOne : Module.Basis (Fin r) Γ(U.toScheme, ⊤) (Fin r →₀ Γ(U.toScheme, ⊤))).map
    (E.trans (freeSectionsEquiv U.toScheme (Fin r))).symm
  let σ : Γ(U.toScheme, ⊤) ≃+* Γ(X, U.ι ''ᵁ ⊤) := (U.ι.appIso ⊤).symm.commRingCatIsoToRingEquiv
  let τ : Γ(F.restrict U.ι, ⊤) ≃+ Γ(F, U.ι ''ᵁ ⊤) :=
    (Scheme.Modules.restrictAppIso U.ι F ⊤).addCommGroupIsoToAddEquiv
  have hτ (a : Γ(U.toScheme, ⊤)) (s : Γ(F.restrict U.ι, ⊤)) : τ (a • s) = σ a • τ s :=
    Scheme.Modules.smul_restrictAppIso_hom_apply U.ι F ⊤ a s
  exact U.ι_image_top ▸ basisOfSemilinear σ τ hτ b

/-- The basis of the stalk induced by a basis of sections over an affine open. -/
def affineStalkBasis {X : Scheme} (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {r : ℕ} (b : Module.Basis (Fin r) Γ(X, U) Γ(F, U)) (x : U) :
    Module.Basis (Fin r) (X.presheaf.stalk x.val) (F.presheaf.stalk x.val) :=
  letI := stalkModule F x.val
  letI := sectionsStalkModule F x.property
  letI : Algebra Γ(X, U) (X.presheaf.stalk x.val) := (X.presheaf.germ U x.val x.property).hom.toAlgebra
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x.val) (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  haveI := isScalarTower_sectionsStalk F x.property
  haveI := isLocalizedModule_germₗ F hU x.property
  b.ofIsLocalizedModule (X.presheaf.stalk x.val) (hU.primeIdealOf x).asIdeal.primeCompl
    (germₗ F x.property)

/-- The affine stalk basis consists of the germs of the section basis. -/
theorem affineStalkBasis_apply {X : Scheme} (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {r : ℕ} (b : Module.Basis (Fin r) Γ(X, U) Γ(F, U)) (x : U) (j : Fin r) :
    affineStalkBasis F hU b x j = (F.presheaf.germ U x.val x.property).hom (b j) := by
  let := stalkModule F x.val
  let := sectionsStalkModule F x.property
  let : Algebra Γ(X, U) (X.presheaf.stalk x.val) := (X.presheaf.germ U x.val x.property).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x.val) (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  have := isScalarTower_sectionsStalk F x.property
  have := isLocalizedModule_germₗ F hU x.property
  exact b.ofIsLocalizedModule_apply (X.presheaf.stalk x.val) (hU.primeIdealOf x).asIdeal.primeCompl
    (germₗ F x.property) j

/-- Coordinates in the stalk basis are the germs of the corresponding
coordinates over the affine open. -/
theorem affineStalkBasis_repr_germ {X : Scheme} (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {r : ℕ} (b : Module.Basis (Fin r) Γ(X, U) Γ(F, U)) (x : U)
    (s : Γ(F, U)) (j : Fin r) :
    (affineStalkBasis F hU b x).repr ((F.presheaf.germ U x.val x.property).hom s) j =
      (X.presheaf.germ U x.val x.property).hom (b.repr s j) := by
  let B := affineStalkBasis F hU b x
  have he : (F.presheaf.germ U x.val x.property).hom s =
      ∑ i : Fin r, (X.presheaf.germ U x.val x.property).hom (b.repr s i) • B i := by
    conv_lhs => rw [← b.sum_repr s]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Scheme.Modules.germ_smul, affineStalkBasis_apply F hU b x]
  rw [he, Module.Basis.repr_sum_self]

#print axioms affineSectionBasisOfIsoFree
#print axioms affineStalkBasis_repr_germ

end HartshorneC.Full
