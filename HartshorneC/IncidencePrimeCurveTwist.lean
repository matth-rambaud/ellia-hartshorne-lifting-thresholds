module

public import HartshorneC.PinchCurveTwist
public import StacksFrontier.AlgebraicGeometry.SectionPowerOverOpen.Basic
public import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor
public import StacksFrontier.AlgebraicGeometry.TensorPowerAssoc.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalLocalizedSections

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory
open Stacks.Ample Stacks.SectionTensorFormula
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (powAddIso)

namespace HartshorneC.PrimeCurveTwist

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
attribute [local instance] Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X : Scheme} {U V : X.Opens}

open Stacks.SheafOfModules in
/-- The product of local sections read in the tensor product of modules. -/
def product (A B : X.Modules) (a : Γ(A, U)) (b : Γ(B, U)) :
    Γ(A ⊗ B, U) :=
  (tensorObjIso X.presheaf (schemeSheafCondition X) A B).inv.val.app (op U)
    (tensorSectionsAt X.presheaf (schemeSheafCondition X) (op U) A B a b)

open Stacks.SheafOfModules in
theorem product_smul (A B : X.Modules) (r s : Γ(X, U)) (a : Γ(A, U)) (b : Γ(B, U)) :
    product A B (r • a) (s • b) = (r * s) • product A B a b := by
  let e : (A ⊗ B : X.Modules) ≅ Scheme.Modules.tensorObj A B :=
    tensorObjIso X.presheaf (schemeSheafCondition X) A B
  exact (congrArg (fun t : Γ(Scheme.Modules.tensorObj A B, U) => e.inv.app U t)
    (Stacks.SectionProduct.tensorSectionsAt_smul_smul A B r s a b)).trans
      (Scheme.Modules.Hom.app_smul e.inv (r * s) _)

open Stacks.SheafOfModules in
theorem product_res (A B : X.Modules) (i : V ⟶ U) (a : Γ(A, U)) (b : Γ(B, U)) :
    (A ⊗ B).presheaf.map i.op (product A B a b) =
      product A B (A.presheaf.map i.op a) (B.presheaf.map i.op b) := by
  let e := tensorObjIso X.presheaf (schemeSheafCondition X) A B
  let w := tensorSectionsAt X.presheaf (schemeSheafCondition X) (op U) A B a b
  exact (PresheafOfModules.naturality_apply e.inv.val i.op w).symm.trans
    (congrArg (fun z => e.inv.val.app (op V) z) (Stacks.SectionProduct.map_tensorSectionsAt A B i a b))

open Stacks.SheafOfModules in
theorem product_whiskerRight {A A' B : X.Modules} (f : A ⟶ A')
    (a : Γ(A, U)) (b : Γ(B, U)) :
    (f ▷ B).app U (product A B a b) = product A' B (f.app U a) b :=
  tensorSectionsAt_sheafInternalHomWhiskerRight X.presheaf (schemeSheafCondition X) A B (op U) f a b

open Stacks.SheafOfModules in
theorem product_whiskerLeft {A B B' : X.Modules} (f : B ⟶ B')
    (a : Γ(A, U)) (b : Γ(B, U)) :
    (A ◁ f).app U (product A B a b) = product A B' a (f.app U b) :=
  tensorSectionsAt_sheafInternalHomWhiskerLeft X.presheaf (schemeSheafCondition X) A B (op U) f a b

open Stacks.SheafOfModules in
theorem product_assoc_inv (A B C : X.Modules) (a : Γ(A, U)) (b : Γ(B, U)) (c : Γ(C, U)) :
    (α_ A B C).inv.app U (product A (B ⊗ C) a (product B C b c)) =
      product (A ⊗ B) C (product A B a b) c := by
  have h := tensorSectionsAt_sheafInternalHomAssociator_inv X.presheaf (schemeSheafCondition X)
    A B C (op U) a b c
  erw [tensorObjIsoRight_inv_tensorSectionsAt X.presheaf (schemeSheafCondition X) A B C (op U),
    tensorObjIsoLeft_inv_tensorSectionsAt X.presheaf (schemeSheafCondition X) A B C (op U)] at h
  exact h

open Stacks.SheafOfModules in
/-- The element (1) expressed in the tensor unit. -/
def localUnit (U : X.Opens) : Γ((𝟙_ X.Modules), U) :=
  (sheafifyUnitIso X.presheaf (schemeSheafCondition X)).inv.val.app (op U) (1 : Γ(X, U))

open Stacks.SheafOfModules in
theorem product_rightUnitor (A : X.Modules) (a : Γ(A, U)) :
    (ρ_ A).hom.app U (product A (𝟙_ X.Modules) a (localUnit U)) = a :=
  tensorSectionsAt_sheafInternalHomRightUnitor_one X.presheaf (schemeSheafCondition X) A
    (op U) a _ (hom_val_app_inv_val_app _ _ _)

variable (H : X.Modules)

abbrev WeightModule (d : ℕ) := natTensorPow H d

abbrev FormModule (M : X.Modules) (d : ℕ) := M ⊗ WeightModule H d

/-- Local multiplication of sections of tensor powers. -/
def mulWeight {d e : ℕ} (a : Γ(WeightModule H d, U)) (b : Γ(WeightModule H e, U)) :
    Γ(WeightModule H (d + e), U) :=
  (powAddIso H d e).hom.app U (product _ _ a b)

/-- Take the nonnegative power of a local section of a tensor power. -/
def powWeight {d : ℕ} (a : Γ(WeightModule H d, U)) :
    (e : ℕ) → Γ(WeightModule H (d * e), U)
  | 0 => localUnit U
  | e + 1 => mulWeight H (powWeight a e) a

/-- Multiply a local section of a twisted module by a section of a tensor power. -/
def smulForm (M : X.Modules) {d e : ℕ} (a : Γ(FormModule H M d, U))
    (b : Γ(WeightModule H e, U)) : Γ(FormModule H M (d + e), U) :=
  ((α_ M (WeightModule H d) (WeightModule H e)).hom ≫ (M ◁ (powAddIso H d e).hom)).app U
    (product _ _ a b)

/-- The powers of a local section used as frames for all degrees. -/
def framePower (h : Γ(H, U)) : (d : ℕ) → Γ(WeightModule H d, U)
  | 0 => localUnit U
  | d + 1 => product (WeightModule H d) H (framePower h d) h

theorem mulWeight_framePower (h : Γ(H, U)) (d e : ℕ) :
    mulWeight H (framePower H h d) (framePower H h e) = framePower H h (d + e) := by
  induction e with
  | zero => exact product_rightUnitor _ _
  | succ e ih =>
    change ((α_ (WeightModule H d) (WeightModule H e) H).inv ≫
      ((powAddIso H d e).hom ▷ H)).app U
        (product _ _ (framePower H h d) (product _ _ (framePower H h e) h)) =
      product _ _ (framePower H h (d + e)) h
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, product_assoc_inv,
      product_whiskerRight]
    exact congrArg (fun s => product (WeightModule H (d + e)) H s h) ih

theorem mulWeight_smul {d e : ℕ} (a : Γ(WeightModule H d, U))
    (b : Γ(WeightModule H e, U)) (r s : Γ(X, U)) :
    mulWeight H (r • a) (s • b) = (r * s) • mulWeight H a b := by
  rw [mulWeight, mulWeight, product_smul, Scheme.Modules.Hom.app_smul]

theorem smulForm_smul (M : X.Modules) {d e : ℕ} (a : Γ(FormModule H M d, U))
    (b : Γ(WeightModule H e, U)) (r s : Γ(X, U)) :
    smulForm H M (r • a) (s • b) = (r * s) • smulForm H M a b := by
  rw [smulForm, smulForm, product_smul, Scheme.Modules.Hom.app_smul]

theorem powWeight_smul {d : ℕ} (a : Γ(WeightModule H d, U)) (r : Γ(X, U)) (e : ℕ) :
    powWeight H (r • a) e = r ^ e • powWeight H a e := by
  induction e with
  | zero =>
    simp only [powWeight, pow_zero]
    exact (one_smul (Γ(X, U)) (localUnit U)).symm
  | succ e ih =>
    change mulWeight H (powWeight H (r • a) e) (r • a) =
      r ^ (e + 1) • mulWeight H (powWeight H a e) a
    rw [ih, mulWeight_smul, pow_succ]

theorem powWeight_framePower (h : Γ(H, U)) (d e : ℕ) :
    powWeight H (framePower H h d) e = framePower H h (d * e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change mulWeight H (powWeight H (framePower H h d) e) (framePower H h d) = _
    rw [ih, mulWeight_framePower]
    rfl

theorem smulForm_frame (M : X.Modules) (m : Γ(M, U)) (h : Γ(H, U)) (d e : ℕ) :
    smulForm H M (product M _ m (framePower H h d)) (framePower H h e) =
      product M _ m (framePower H h (d + e)) := by
  have ha := product_assoc_inv M (WeightModule H d) (WeightModule H e)
    m (framePower H h d) (framePower H h e)
  rw [smulForm, ← ha, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have he (z : Γ(M ⊗ (WeightModule H d ⊗ WeightModule H e), U)) :
      (α_ M (WeightModule H d) (WeightModule H e)).hom.app U
        ((α_ M (WeightModule H d) (WeightModule H e)).inv.app U z) = z := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
      Scheme.Modules.Hom.id_app]
    rfl
  rw [he]
  rw [product_whiskerLeft]
  exact congrArg (product M _ m) (mulWeight_framePower H h d e)

theorem app_res {A B : X.Modules} (f : A ⟶ B) (i : V ⟶ U) (s : Γ(A, U)) :
    B.presheaf.map i.op (f.app U s) = f.app V (A.presheaf.map i.op s) :=
  (PresheafOfModules.naturality_apply f.val i.op s).symm

open Stacks.SheafOfModules in
theorem localUnit_res (i : V ⟶ U) :
    (𝟙_ X.Modules : X.Modules).presheaf.map i.op (localUnit U) = localUnit V := by
  let e : X.unitModule ≅ (𝟙_ X.Modules) :=
    (sheafifyUnitIso X.presheaf (schemeSheafCondition X)).symm
  have h := (PresheafOfModules.naturality_apply e.hom.val i.op (1 : Γ(X, U))).symm
  exact h.trans (congrArg (fun t : Γ(X, V) => e.hom.app V t)
    (map_one (X.presheaf.map i.op).hom))

theorem mulWeight_res {d e : ℕ} (i : V ⟶ U) (a : Γ(WeightModule H d, U))
    (b : Γ(WeightModule H e, U)) :
    (WeightModule H (d + e)).presheaf.map i.op (mulWeight H a b) =
      mulWeight H ((WeightModule H d).presheaf.map i.op a)
        ((WeightModule H e).presheaf.map i.op b) := by
  rw [mulWeight, mulWeight, app_res, product_res]

theorem smulForm_res (M : X.Modules) {d e : ℕ} (i : V ⟶ U)
    (a : Γ(FormModule H M d, U)) (b : Γ(WeightModule H e, U)) :
    (FormModule H M (d + e)).presheaf.map i.op (smulForm H M a b) =
      smulForm H M ((FormModule H M d).presheaf.map i.op a)
        ((WeightModule H e).presheaf.map i.op b) := by
  rw [smulForm, smulForm, app_res, product_res]

theorem powWeight_res {d : ℕ} (i : V ⟶ U) (a : Γ(WeightModule H d, U)) (e : ℕ) :
    (WeightModule H (d * e)).presheaf.map i.op (powWeight H a e) =
      powWeight H ((WeightModule H d).presheaf.map i.op a) e := by
  induction e with
  | zero => exact localUnit_res i
  | succ e ih =>
    change (WeightModule H (d * e + d)).presheaf.map i.op (mulWeight H (powWeight H a e) a) = _
    rw [mulWeight_res, ih]
    rfl

theorem framePower_smul (h : Γ(H, U)) (r : Γ(X, U)) (d : ℕ) :
    framePower H (r • h) d = r ^ d • framePower H h d := by
  induction d with
  | zero =>
    simp only [framePower, pow_zero]
    exact (one_smul (Γ(X, U)) (localUnit U)).symm
  | succ d ih =>
    change product _ _ (framePower H (r • h) d) (r • h) =
      r ^ (d + 1) • product _ _ (framePower H h d) h
    rw [ih, product_smul, pow_succ]

theorem framePower_res (i : V ⟶ U) (h : Γ(H, U)) (d : ℕ) :
    (WeightModule H d).presheaf.map i.op (framePower H h d) =
      framePower H (H.presheaf.map i.op h) d := by
  induction d with
  | zero => exact localUnit_res i
  | succ d ih =>
    change (WeightModule H d ⊗ H).presheaf.map i.op (product _ _ (framePower H h d) h) = _
    rw [product_res, ih]
    rfl

def weightModule_iso_embeddedTwist {k : Type} [Field k]
    (i : X ⟶ polynomialP3 (.of k)) (d : ℕ) :
    WeightModule (embeddedTwist i 1) d ≅ embeddedTwist i d :=
  embeddedTwist_tensorPowIso i d

def formModule_iso_embeddedTwist {k : Type} [Field k]
    (i : X ⟶ polynomialP3 (.of k)) (M : X.Modules) (d : ℕ) :
    FormModule (embeddedTwist i 1) M d ≅
      Stacks.RelativeVeryAmple.tensorModules X M (embeddedTwist i d) :=
  whiskerLeftIso M (weightModule_iso_embeddedTwist i d) ≪≫
    Stacks.AmplePullbackPart1.tensorIsoTensorModules X M (embeddedTwist i d)

end HartshorneC.PrimeCurveTwist
