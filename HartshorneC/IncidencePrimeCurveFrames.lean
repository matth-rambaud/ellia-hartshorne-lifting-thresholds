module

public import HartshorneC.IncidencePrimeCurveTwist
public import StacksFrontier.AlgebraicGeometry.Modules.StalkBasisSections
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkFree
public import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory
open Stacks.Divisors Stacks.ModuleStalk Stacks.SectionTensorFormula

namespace HartshorneC.PrimeCurveTwist

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme} {U V : X.Opens}

/-- A local section that spans every stalk over its domain. -/
structure Frame (L : X.Modules) (U : X.Opens) where
  generator : Γ(L, U)
  basis : ∀ x : U, IsStalkBasis L x.val (L.presheaf.germ U x.val x.property generator)

namespace Frame

variable {L N : X.Modules}

def res (a : Frame L U) (i : V ⟶ U) : Frame L V where
  generator := L.presheaf.map i.op a.generator
  basis x := by
    rw [L.presheaf.germ_res_apply]
    exact a.basis ⟨x.val, i.le x.property⟩

def coord (a : Frame L U) : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(X, U) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (Γ(X, U)) (Γ(L, U)) a.generator)
    (by
      change Function.Bijective (fun c : Γ(X, U) => c • a.generator)
      simpa using (bijective_smul_of_isStalkBasis L a.generator
        (fun x hx => a.basis ⟨x, hx⟩) (V := U) le_rfl))).symm

theorem coord_smul (a : Frame L U) (s : Γ(L, U)) : a.coord s • a.generator = s :=
  a.coord.symm_apply_apply s

theorem coord_of_smul (a : Frame L U) (r : Γ(X, U)) : a.coord (r • a.generator) = r :=
  a.coord.apply_symm_apply r

theorem coord_germ (a : Frame L U) (s : Γ(L, U)) (x : U) :
    (a.basis x).coord (L.presheaf.germ U x.val x.property s) =
      (X.presheaf.germ U x.val x.property).hom (a.coord s) := by
  conv_lhs => rw [← a.coord_smul s, Scheme.Modules.germ_smul, IsStalkBasis.coord_smul]

theorem coord_res (a : Frame L U) (s : Γ(L, U)) (i : V ⟶ U) :
    (a.res i).coord (L.presheaf.map i.op s) = X.presheaf.map i.op (a.coord s) := by
  conv_lhs => rw [← a.coord_smul s, Scheme.Modules.map_smul]
  exact (a.res i).coord_of_smul _

theorem coord_change_unit (a b : Frame L U) (x : U) :
    IsUnit ((X.presheaf.germ U x.val x.property).hom (a.coord b.generator)) := by
  obtain ⟨u, hu, he⟩ := exists_isUnit_smul_eq (a.basis x) (b.basis x)
  have hg := congrArg (L.presheaf.germ U x.val x.property) (a.coord_smul b.generator)
  rw [Scheme.Modules.germ_smul, he] at hg
  exact (a.basis x).injective hg ▸ hu

theorem isStalkBasis_iso {x : X} (e : L ≅ N) {s : L.presheaf.stalk x}
    (h : IsStalkBasis L x s) : IsStalkBasis N x (equivOfIso e x s) := by
  have he (r : X.presheaf.stalk x) : r • equivOfIso e x s = equivOfIso e x (r • s) :=
    (map_smul (equivOfIso e x) r s).symm
  show Function.Bijective (fun r : X.presheaf.stalk x => r • equivOfIso e x s)
  simp only [he]
  exact (equivOfIso e x).bijective.comp h

def ofIso (a : Frame L U) (e : L ≅ N) : Frame N U where
  generator := e.hom.app U a.generator
  basis x := by
    rw [← mapFun_germ]
    exact isStalkBasis_iso e (a.basis x)

theorem stalkCoord_iso {x : X} (e : L ≅ N) {m : L.presheaf.stalk x}
    (hm : IsStalkBasis L x m) (s : Γ(L, ⊤)) :
    (isStalkBasis_iso e hm).coord ((N.presheaf.Γgerm x).hom (e.hom.app ⊤ s)) =
      hm.coord ((L.presheaf.Γgerm x).hom s) := by
  let g := (L.presheaf.Γgerm x).hom s
  change (isStalkBasis_iso e hm).coord ((N.presheaf.Γgerm x).hom (e.hom.app ⊤ s)) = hm.coord g
  rw [← mapFun_Γgerm]
  change (isStalkBasis_iso e hm).coord (equivOfIso e x g) = hm.coord g
  have hg : hm.coord g • equivOfIso e x m = equivOfIso e x g :=
    ((equivOfIso e x).map_smul (hm.coord g) m).symm.trans
      (congrArg (equivOfIso e x) (hm.smul_coord g))
  rw [← hg, IsStalkBasis.coord_smul]

theorem iso_app_hom_inv (e : L ≅ N) (s : Γ(N, U)) : e.hom.app U (e.inv.app U s) = s := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
    Scheme.Modules.Hom.id_app]
  rfl

theorem iso_app_inv_hom (e : L ≅ N) (s : Γ(L, U)) : e.inv.app U (e.hom.app U s) = s :=
  iso_app_hom_inv e.symm s

open Stacks.SheafOfModules in
def prod (a : Frame L U) (b : Frame N U) : Frame (L ⊗ N) U where
  generator := product L N a.generator b.generator
  basis x := by
    let e : (L ⊗ N : X.Modules) ≅ Scheme.Modules.tensorObj L N :=
      tensorObjIso X.presheaf (schemeSheafCondition X) L N
    let t : Γ(Scheme.Modules.tensorObj L N, U) :=
      tensorSectionsAt X.presheaf (schemeSheafCondition X) (op U) L N a.generator b.generator
    have ht : (Scheme.Modules.tensorObj L N).presheaf.germ U x.val x.property t =
        tensorStalkTmul L N x.val (L.presheaf.germ U x.val x.property a.generator)
          (N.presheaf.germ U x.val x.property b.generator) :=
      (tensorStalkEquiv L N x.val).injective
        ((Stacks.SectionProduct.tensorStalkEquiv_germ_tensorSectionsAt L N x.val U x.property
          a.generator b.generator).trans (tensorStalkEquiv_tensorStalkTmul L N x.val _ _).symm)
    change IsStalkBasis _ _ ((L ⊗ N).presheaf.germ U x.val x.property (e.inv.app U t))
    rw [← mapFun_germ, ht]
    exact isStalkBasis_iso e.symm (isStalkBasis_tensorStalkTmul L N x.val (a.basis x) (b.basis x))

open Stacks.SheafOfModules in
def unit (U : X.Opens) : Frame (𝟙_ X.Modules) U where
  generator := localUnit U
  basis x := by
    refine isStalkBasis_germ_of_bijective_smul (L := 𝟙_ X.Modules) (localUnit U) (fun W hW => ?_)
      x.val x.property
    rw [localUnit_res (homOfLE hW)]
    let e : X.unitModule ≅ (𝟙_ X.Modules) :=
      (sheafifyUnitIso X.presheaf (schemeSheafCondition X)).symm
    have he (r : Γ(X, W)) : r • localUnit W = e.hom.app W r :=
      ((Scheme.Modules.Hom.app_smul e.hom r (1 : Γ(X, W))).symm.trans
        (congrArg (fun t : Γ(X, W) => e.hom.app W t) (mul_one r)))
    simp only [he]
    exact ⟨Function.LeftInverse.injective (iso_app_inv_hom e),
      Function.RightInverse.surjective (iso_app_hom_inv e)⟩

def weight (h : Frame L U) : (d : ℕ) → Frame (WeightModule L d) U
  | 0 => unit U
  | d + 1 => (weight h d).prod h

def form (m : Frame N U) (h : Frame L U) (d : ℕ) : Frame (FormModule L N d) U :=
  m.prod (h.weight d)

@[simp] theorem weight_section (h : Frame L U) (d : ℕ) :
    (h.weight d).generator = framePower L h.generator d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change product _ _ (h.weight d).generator h.generator = product _ _ (framePower L h.generator d) h.generator
    rw [ih]

@[simp] theorem form_section (m : Frame N U) (h : Frame L U) (d : ℕ) :
    (m.form h d).generator = product N _ m.generator (framePower L h.generator d) :=
  congrArg (product N _ m.generator) (h.weight_section d)

end Frame

theorem exists_frame (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧ Nonempty (Frame L U) := by
  let _ : ∀ x : X.toRingedSpace.carrier,
      IsLocalRing (Stacks.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x) :=
    fun x => X.isLocalRing x
  let _ : SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X L)
  obtain ⟨U, hx, a, ha⟩ :=
    Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible (X := X.toRingedSpace) L x
  exact ⟨U, hx, ⟨⟨a, fun y => isStalkBasis_germ_of_bijective_smul a ha y.val y.property⟩⟩⟩

end HartshorneC.PrimeCurveTwist
