module

public import HartshorneC.DivisorSheafExtension
public import HartshorneC.DivisorSheafComparison
public import HartshorneC.DivisorKoszulBranch
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace HartshorneC.BranchSheaf

universe u u' v w

variable {C : Type u'} [Category.{v} C] [Abelian C]
variable {R : Type u} [CommRing R]

/-- The quotient by a branch equation is the actual cokernel of that
equation acting on the free module of rank one. -/
def principalQuotientIsCokernel (x : R) :
    IsColimit (CokernelCofork.ofπ (f := koszulCoefficient x)
      (ModuleCat.ofHom (branchQuotientMap x)) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))) := by
  have hex : Function.Exact (koszulCoefficient x).hom (branchQuotientMap x) := by
    intro r
    change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) r = 0 ↔ ∃ z, x * z = r
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun z => eq_comm
  exact ModuleCat.isColimitCokernelCofork (koszulCoefficient x)
    (ModuleCat.ofHom (branchQuotientMap x)) hex Ideal.Quotient.mk_surjective

variable (F : C ⥤ ModuleCat.{u} R) [F.Additive] [PreservesFiniteColimits F]
variable {A M : C}

/-- If an inclusion is multiplication by a scalar in two local frames,
its sheaf cokernel becomes the corresponding principal quotient. -/
def quotientFrame (a : A ⟶ M) (eA : F.obj A ≅ ModuleCat.of R R)
    (eM : F.obj M ≅ ModuleCat.of R R) (x : R)
    (ha : F.map a ≫ eM.hom = eA.hom ≫ koszulCoefficient x) :
    {e : F.obj (cokernel a) ≅ ModuleCat.of R (BranchQuotient x) //
      F.map (cokernel.π a) ≫ e.hom = eM.hom ≫ ModuleCat.ofHom (branchQuotientMap x)} := by
  let h₁ := isColimitOfHasCokernelOfPreservesColimit F a
  let h₂ := CokernelCofork.isColimitOfIsColimitOfIff (principalQuotientIsCokernel x)
    (F.map a) eM (by
    intro W z
    have h : F.map a ≫ eM.hom ≫ z = eA.hom ≫ koszulCoefficient x ≫ z := by
      rw [← Category.assoc, ha, Category.assoc]
    rw [h, ← cancel_epi eA.hom, comp_zero])
  exact ⟨h₁.coconePointUniqueUpToIso h₂,
    h₁.comp_coconePointUniqueUpToIso_hom h₂ WalkingParallelPair.one⟩

variable [PreservesFiniteLimits F] {B : C} (a : A ⟶ M) (b : B ⟶ M)
variable [Mono a] [Mono b]

/-- Trivializing the two branch inclusions constructs the comparison of
the transported sheaf extension with the explicit local branch extension. -/
def localComparison
    (eA : F.obj A ≅ ModuleCat.of R R) (eB : F.obj B ≅ ModuleCat.of R R)
    (eM : F.obj M ≅ ModuleCat.of R R) (x y : R)
    (ha : F.map a ≫ eM.hom = eA.hom ≫ koszulCoefficient x)
    (hb : F.map b ≫ eM.hom = eB.hom ≫ koszulCoefficient y)
    (hxy : IsLeftRegular (x * y)) (hy : ∀ r : R, x ∣ y * r → x ∣ r) :
    ((extension a b).map F).MiddleComparison (branchTwoExtension x y hxy hy) := by
  let qa := quotientFrame F a eA eM x ha
  let qb := quotientFrame F b eB eM y hb
  let G := extension a b
  let K := branchTwoExtension x y hxy hy
  let eProd := ModuleCat.biprodIsoProd (ModuleCat.of R (BranchQuotient x))
    (ModuleCat.of R (BranchQuotient y))
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  let eD : F.obj (cokernel a ⊞ cokernel b) ≅
      ModuleCat.of R (BranchQuotient x × BranchQuotient y) :=
    F.mapBiprod (cokernel a) (cokernel b) ≪≫ biprod.mapIso qa.val qb.val ≪≫ eProd
  refine ⟨eM, eD, ?_⟩
  change (F.map G.g ≫ F.map G.h) ≫ eD.hom = eM.hom ≫ (K.g ≫ K.h)
  have hG : G.g ≫ G.h = diagonal a b := kernel.lift_ι _ _ _
  rw [← F.map_comp, hG]
  change F.map (diagonal a b) ≫ eD.hom = eM.hom ≫ ModuleCat.ofHom (branchDiagonal x y)
  apply (cancel_mono eProd.inv).mp
  simp only [eD, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [diagonal, ← Category.assoc, biprod.map_lift_mapBiprod]
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.mapIso_hom, biprod.map_fst, eProd,
      ModuleCat.biprodIsoProd_inv_comp_fst]
    rw [← Category.assoc, biprod.lift_fst, qa.property]
    rfl
  · simp only [Category.assoc, biprod.mapIso_hom, biprod.map_snd, eProd,
      ModuleCat.biprodIsoProd_inv_comp_snd]
    rw [← Category.assoc, biprod.lift_snd, qb.property]
    rfl

variable [HasExt.{w} C]

/-- A nonzero local residue coefficient forces a nonzero global Yoneda
pushout for the branch-difference extension. -/
theorem extension_yoneda_comp_ne_zero_of_local
    (eA : F.obj A ≅ ModuleCat.of R R) (eB : F.obj B ≅ ModuleCat.of R R)
    (eM : F.obj M ≅ ModuleCat.of R R) (x y c : R)
    (ha : F.map a ≫ eM.hom = eA.hom ≫ koszulCoefficient x)
    (hb : F.map b ≫ eM.hom = eB.hom ≫ koszulCoefficient y)
    (hx : IsLeftRegular x) (hxy : IsLeftRegular (x * y)) (hy : ∀ r : R, x ∣ y * r → x ∣ r)
    {W : C} (t : pullback a b ⟶ W) (q : F.obj W ⟶ ModuleCat.of R R)
    (ht : F.map t ≫ q =
      (localComparison F a b eA eB eM x y ha hb hxy hy).leftIso.hom ≫ koszulCoefficient c)
    (hnz : Ideal.Quotient.mk (Ideal.span ({x, y} : Set R)) c ≠ 0) :
    (extension a b).yoneda.comp (Ext.mk₀ t) (add_zero 2) ≠ 0 := by
  let cmp := localComparison F a b eA eB eM x y ha hb hxy hy
  exact yoneda_comp_ne_zero_of_branch_localization (extension a b) F x y c hx hxy hy t
    cmp.leftIso.hom cmp.rightIso q cmp.yoneda_naturality ht hnz

end HartshorneC.BranchSheaf
