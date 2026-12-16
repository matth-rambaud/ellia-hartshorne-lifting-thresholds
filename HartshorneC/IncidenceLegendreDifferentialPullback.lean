module

public import HartshorneC.IncidenceLegendreFrobenius
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.RelativeFrobenius
public import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.ReesPullback

/-!
# Pulling back relative differentials along Legendre curve morphisms
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

namespace HartshorneC.IncidenceLegendre

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

variable {X X' X'' S S' S'' : Scheme.{u}}

local notation "Ω" => Scheme.Hom.relativeDifferentials
local notation "d" => Scheme.Hom.universalRelativeDerivation

/-- Pull a relative differential back along the upper edge of a commuting
square, with values on any open contained in the inverse image. -/
def pullDifferential (i : X' ⟶ X) (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S)
    (hi : i ≫ f = f' ≫ g) (U : X.Opens) (V : X'.Opens) (hV : V ≤ i ⁻¹ᵁ U) :
    Γ(Ω f, U) →+ Γ(Ω f', V) :=
  ((relativeDifferentialsMap i f f' g hi).val.app (op V)).hom.toAddMonoidHom.comp
    ((((Scheme.Modules.pullback i).obj (Ω f)).val.map (homOfLE hV).op).hom.toAddMonoidHom.comp
      ((((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (Ω f)).val.app
        (op U)).hom.toAddMonoidHom))

theorem pullDifferential_apply (i : X' ⟶ X) (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S)
    (hi : i ≫ f = f' ≫ g) (U : X.Opens) (V : X'.Opens) (hV : V ≤ i ⁻¹ᵁ U)
    (a : Γ(Ω f, U)) :
    pullDifferential i f f' g hi U V hV a =
      (relativeDifferentialsMap i f f' g hi).val.app (op V)
        (Scheme.Modules.pullbackSection i (Ω f) U V hV a) :=
  rfl

@[simp]
theorem pullDifferential_d (i : X' ⟶ X) (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S)
    (hi : i ≫ f = f' ≫ g) (U : X.Opens) (V : X'.Opens) (hV : V ≤ i ⁻¹ᵁ U) (a : Γ(X, U)) :
    pullDifferential i f f' g hi U V hV ((d f).d a) = (d f').d (i.appLE U V hV a) :=
  relativeDifferentialsMap_pullbackSection i f f' g hi U V hV a

theorem pullDifferential_preimage_d (i : X' ⟶ X) (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S)
    (hi : i ≫ f = f' ≫ g) (U : X.Opens) (a : Γ(X, U)) :
    pullDifferential i f f' g hi U (i ⁻¹ᵁ U) le_rfl ((d f).d a) = (d f').d (i.app U a) := by
  rw [pullDifferential_d, Scheme.Hom.appLE_preimage_self]

theorem pullDifferential_restrict (i : X' ⟶ X) (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S)
    (hi : i ≫ f = f' ≫ g) {U W : X.Opens} (h : W ≤ U) (a : Γ(Ω f, U)) :
    (Ω f').presheaf.map (homOfLE (i.preimage_mono h)).op
        (pullDifferential i f f' g hi U (i ⁻¹ᵁ U) le_rfl a) =
      pullDifferential i f f' g hi W (i ⁻¹ᵁ W) le_rfl
        ((Ω f).presheaf.map (homOfLE h).op a) := by
  let c := relativeDifferentialsMap i f f' g hi
  change (Ω f').val.map (homOfLE (i.preimage_mono h)).op
    (c.val.app (op (i ⁻¹ᵁ U)) (Scheme.Modules.pullbackSection i (Ω f) U (i ⁻¹ᵁ U) le_rfl a)) = _
  rw [← PresheafOfModules.naturality_apply c.val, Stacks.Conormal.pullbackSection_restrict]
  rfl

theorem pullDifferential_smul (i : X' ⟶ X) (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S)
    (hi : i ≫ f = f' ≫ g) (U : X.Opens) (r : Γ(X, U)) (a : Γ(Ω f, U)) :
    pullDifferential i f f' g hi U (i ⁻¹ᵁ U) le_rfl (r • a) =
      i.app U r • pullDifferential i f f' g hi U (i ⁻¹ᵁ U) le_rfl a := by
  change (relativeDifferentialsMap i f f' g hi).val.app (op (i ⁻¹ᵁ U))
    (Scheme.Modules.pullbackSection i (Ω f) U (i ⁻¹ᵁ U) le_rfl (r • a)) = _
  rw [Stacks.Conormal.pullbackSection_smul]
  exact ((relativeDifferentialsMap i f f' g hi).val.app (op (i ⁻¹ᵁ U))).hom.map_smul _ _

/-- Pullback of global regular relative differentials. -/
abbrev pullGlobalDifferential (i : X' ⟶ X) (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S)
    (hi : i ≫ f = f' ≫ g) : Γ(Ω f, ⊤) →+ Γ(Ω f', ⊤) :=
  pullDifferential i f f' g hi ⊤ ⊤ (by simp)

theorem pullDifferential_top_zero_of_global_zero (i : X' ⟶ X) (f : X ⟶ S) (f' : X' ⟶ S')
    (g : S' ⟶ S) (hi : i ≫ f = f' ≫ g) (ω : Γ(Ω f, ⊤))
    (hω : pullGlobalDifferential i f f' g hi ω = 0) :
    pullDifferential i f f' g hi ⊤ (i ⁻¹ᵁ ⊤) le_rfl ω = 0 := by
  let V := i ⁻¹ᵁ (⊤ : X.Opens)
  let hV : V ≤ (⊤ : X'.Opens) := le_top
  let c := relativeDifferentialsMap i f f' g hi
  have hr :
      (Ω f').presheaf.map (homOfLE hV).op (pullGlobalDifferential i f f' g hi ω) =
        pullDifferential i f f' g hi ⊤ V le_rfl ω := by
    change (Ω f').val.map (homOfLE hV).op (c.val.app (op ⊤)
      (Scheme.Modules.pullbackSection i (Ω f) ⊤ ⊤ (by simp) ω)) =
        c.val.app (op V) (Scheme.Modules.pullbackSection i (Ω f) ⊤ V le_rfl ω)
    rw [← PresheafOfModules.naturality_apply c.val]
    apply congrArg (fun z => c.val.app (op V) z)
    unfold Scheme.Modules.pullbackSection
    rw [← PresheafOfModules.map_comp_apply]
    rfl
  rw [hω] at hr
  exact hr.symm.trans (map_zero ((Ω f').presheaf.map (homOfLE hV).op).hom)

private theorem compare_comp_apply {F : X.Modules} {G : X'.Modules} {H : X''.Modules}
    (i : X' ⟶ X) (j : X'' ⟶ X') (c : (Scheme.Modules.pullback i).obj F ⟶ G)
    (c' : (Scheme.Modules.pullback j).obj G ⟶ H)
    (U : X.Opens) (V : X'.Opens) (W : X''.Opens)
    (hV : V ≤ i ⁻¹ᵁ U) (hW : W ≤ j ⁻¹ᵁ V) (h : W ≤ (j ≫ i) ⁻¹ᵁ U) (ω : Γ(F, U)) :
    ((Scheme.Modules.pullbackComp j i).inv.app F ≫
      (Scheme.Modules.pullback j).map c ≫ c').val.app (op W)
        (Scheme.Modules.pullbackSection (j ≫ i) F U W h ω) =
      c'.val.app (op W) (Scheme.Modules.pullbackSection j G V W hW
        (c.val.app (op V) (Scheme.Modules.pullbackSection i F U V hV ω))) := by
  let e := (Scheme.Modules.pullbackComp j i).app F
  let w := Scheme.Modules.pullbackSection j ((Scheme.Modules.pullback i).obj F) V W hW
    (Scheme.Modules.pullbackSection i F U V hV ω)
  rw [← Scheme.Modules.pullbackSection_comp j i F U V W hV hW h ω]
  change c'.val.app (op W) (((Scheme.Modules.pullback j).map c).val.app (op W)
    (e.inv.val.app (op W) (e.hom.val.app (op W) w))) = _
  have he : e.inv.val.app (op W) (e.hom.val.app (op W) w) = w :=
    congrArg (fun q => q.val.app (op W) w) e.hom_inv_id
  rw [he, Scheme.Modules.pullbackSection_naturality j c V W hW]

private theorem relativeDifferentialsMap_comp_general
    (i : X' ⟶ X) (j : X'' ⟶ X') (f : X ⟶ S) (f' : X' ⟶ S') (f'' : X'' ⟶ S'')
    (g : S' ⟶ S) (g' : S'' ⟶ S') (hi : i ≫ f = f' ≫ g) (hj : j ≫ f' = f'' ≫ g')
    (hij : (j ≫ i) ≫ f = f'' ≫ (g' ≫ g)) :
    (Scheme.Modules.pullbackComp j i).inv.app (Ω f) ≫
      (Scheme.Modules.pullback j).map (relativeDifferentialsMap i f f' g hi) ≫
        relativeDifferentialsMap j f' f'' g' hj =
      relativeDifferentialsMap (j ≫ i) f f'' (g' ≫ g) hij := by
  apply (isRelativeDifferentialsMap_iff_eq (j ≫ i) f f'' (g' ≫ g) hij _).mp
  intro U a
  rw [Adjunction.homEquiv_apply]
  change ((Scheme.Modules.pullbackComp j i).inv.app (Ω f) ≫
    (Scheme.Modules.pullback j).map (relativeDifferentialsMap i f f' g hi) ≫
    relativeDifferentialsMap j f' f'' g' hj).val.app (op ((j ≫ i) ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction (j ≫ i)).unit.app (Ω f)).val.app
        (op U) ((d f).d a)) = _
  rw [← Stacks.Conormal.pullbackSection_self]
  rw [compare_comp_apply i j _ _ U (i ⁻¹ᵁ U) ((j ≫ i) ⁻¹ᵁ U) le_rfl le_rfl le_rfl,
    relativeDifferentialsMap_pullbackSection, relativeDifferentialsMap_pullbackSection]
  change (d f'').d ((j.appLE (i ⁻¹ᵁ U) (j ⁻¹ᵁ (i ⁻¹ᵁ U)) le_rfl)
    ((i.appLE U (i ⁻¹ᵁ U) le_rfl) a)) = _
  rw [Scheme.Hom.appLE_preimage_self, Scheme.Hom.appLE_preimage_self, Scheme.Hom.comp_app,
    CommRingCat.comp_apply]
  rfl

theorem pullGlobalDifferential_comp
    (i : X' ⟶ X) (j : X'' ⟶ X') (f : X ⟶ S) (f' : X' ⟶ S') (f'' : X'' ⟶ S'')
    (g : S' ⟶ S) (g' : S'' ⟶ S') (hi : i ≫ f = f' ≫ g) (hj : j ≫ f' = f'' ≫ g')
    (hij : (j ≫ i) ≫ f = f'' ≫ (g' ≫ g)) (ω : Γ(Ω f, ⊤)) :
    pullGlobalDifferential j f' f'' g' hj (pullGlobalDifferential i f f' g hi ω) =
      pullGlobalDifferential (j ≫ i) f f'' (g' ≫ g) hij ω := by
  change _ = (relativeDifferentialsMap (j ≫ i) f f'' (g' ≫ g) hij).val.app (op ⊤)
    (Scheme.Modules.pullbackSection (j ≫ i) (Ω f) ⊤ ⊤ (by simp) ω)
  rw [← relativeDifferentialsMap_comp_general i j f f' f'' g g' hi hj hij,
    compare_comp_apply i j _ _ ⊤ ⊤ ⊤ (by simp) (by simp) (by simp)]
  rfl

theorem pullGlobalDifferential_congr {i₁ i₂ : X' ⟶ X}
    (e : i₁ = i₂) (f : X ⟶ S) (f' : X' ⟶ S') (g₁ g₂ : S' ⟶ S)
    (h₁ : i₁ ≫ f = f' ≫ g₁) (h₂ : i₂ ≫ f = f' ≫ g₂) :
    pullGlobalDifferential i₁ f f' g₁ h₁ = pullGlobalDifferential i₂ f f' g₂ h₂ := by
  subst i₂
  ext ω
  change (relativeDifferentialsMap i₁ f f' g₁ h₁).val.app (op ⊤) _ =
    (relativeDifferentialsMap i₁ f f' g₂ h₂).val.app (op ⊤) _
  rw [relativeDifferentialsMap_eq_of_comm g₁ g₂ h₁ h₂]

section Frobenius

open Stacks.Frobenius

theorem relativeDifferentialsMap_eq_zero_of_frobenius (p : ℕ) [Fact p.Prime]
    (hS : IsInCharacteristic S p) {b : X ⟶ X'} (c : X ⟶ S) (q : X' ⟶ S) (F : X' ⟶ X)
    (hF : F ≫ c = q) (hPB : IsPullback b c q (absoluteFrobenius S p hS))
    (hb : F ≫ b = absoluteFrobenius X' p (isInCharacteristic_of_hom q p hS)) :
    relativeDifferentialsMap F c q (𝟙 S) (hF.trans (Category.comp_id _).symm) = 0 := by
  subst q
  symm
  apply (isRelativeDifferentialsMap_iff_eq _ _ _ _ _ _).mp
  intro U a
  rw [Adjunction.homEquiv_apply, Functor.map_zero, Limits.comp_zero]
  change 0 = (d (F ≫ c)).d ((F.app U).hom a)
  exact (d_relativeFrobenius_app_eq_zero p hS F hPB hb U a).symm

private theorem pullGlobalDifferential_eq_zero_of_map_eq_zero (i : X' ⟶ X)
    (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S) (hi : i ≫ f = f' ≫ g)
    (hzero : relativeDifferentialsMap i f f' g hi = 0) (ω : Γ(Ω f, ⊤)) :
    pullGlobalDifferential i f f' g hi ω = 0 := by
  change (relativeDifferentialsMap i f f' g hi).val.app (op ⊤) _ = _
  rw [hzero]
  rfl

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "F" => relativeFrobenius p
local notation "proj[" a "]" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.map (family a)

theorem relativeDifferentialsMap_legendre_frobenius (param : k) :
    relativeDifferentialsMap (F param) proj[frobenius k p param] proj[param] (𝟙 S₀)
      ((relativeFrobenius_projection p param).trans (Category.comp_id _).symm) = 0 :=
  relativeDifferentialsMap_eq_zero_of_frobenius p (isInCharacteristic_spec k p)
    _ _ _ (relativeFrobenius_projection p param) (isPullback_absoluteFrobenius p param)
    (relativeFrobenius_mapFamily p param)

theorem pullGlobalDifferential_legendre_frobenius_eq_zero (param : k)
    (ω : Γ(Ω proj[frobenius k p param], ⊤)) :
    pullGlobalDifferential (F param) proj[frobenius k p param] proj[param] (𝟙 S₀)
      ((relativeFrobenius_projection p param).trans (Category.comp_id _).symm) ω = 0 :=
  pullGlobalDifferential_eq_zero_of_map_eq_zero _ _ _ _ _
    (relativeDifferentialsMap_legendre_frobenius p param) ω

end Frobenius

#print axioms pullGlobalDifferential_comp
#print axioms pullGlobalDifferential_legendre_frobenius_eq_zero

end HartshorneC.IncidenceLegendre
