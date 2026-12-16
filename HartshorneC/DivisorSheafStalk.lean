module

public import HartshorneC.DivisorSheafLocal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
public import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.StalkRingComparison
public import StacksFrontier.Topology.Sheaves.Modules.StalkExactness
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace HartshorneC.BranchSheaf

universe u w

/-- The two ring-valued descriptions of the scheme stalk. -/
abbrev stalkRingComparison (X : Scheme.{u}) (p : X) :
    (X.presheaf.stalk p : Type u) ≃+*
      (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj p : Type u) :=
  Stacks.PullbackTensorIso.stalkRingEquiv X.toRingedSpace p

/-- Take the stalk of a sheaf of modules over a scheme, with scalars in the
commutative local ring of the scheme. -/
def stalkFunctor (X : Scheme.{u}) (p : X) :
    X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk p) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf p ⋙
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (stalkRingComparison X p)).functor

instance stalkFunctor_additive (X : Scheme.{u}) (p : X) :
    (stalkFunctor X p).Additive := by
  let F := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf p
  let G := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (stalkRingComparison X p)).functor
  let : F.Additive :=
    Functor.additive_of_preserves_binary_products _
  let : G.Additive := inferInstanceAs
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (stalkRingComparison X p)).functor.Additive
  change (F ⋙ G).Additive
  infer_instance

instance stalkFunctor_preservesFiniteLimits (X : Scheme.{u}) (p : X) :
    PreservesFiniteLimits (stalkFunctor X p) := by
  let F := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf p
  let G := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (stalkRingComparison X p)
  let : PreservesFiniteLimits F :=
    AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits X.ringCatSheaf p
  let : PreservesLimits G.functor := Adjunction.rightAdjoint_preservesLimits G.symm.toAdjunction
  change PreservesFiniteLimits (F ⋙ G.functor)
  exact comp_preservesFiniteLimits _ _

instance stalkFunctor_preservesFiniteColimits (X : Scheme.{u}) (p : X) :
    PreservesFiniteColimits (stalkFunctor X p) := by
  let F := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf p
  let G := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (stalkRingComparison X p)
  let : PreservesFiniteColimits F :=
    AlgebraicGeometry.SheafOfModules.instPreservesFiniteColimitsStalkFunctor X.ringCatSheaf p
  let : PreservesColimits G.functor := Adjunction.leftAdjoint_preservesColimits G.toAdjunction
  change PreservesFiniteColimits (F ⋙ G.functor)
  exact comp_preservesFiniteColimits _ _

/-- The value of a coefficient morphism in a chosen frame of its source
and a map from its target to the local ring. -/
def coefficientInFrame {R : Type u} [CommRing R] {N P : ModuleCat.{u} R}
    (e : N ≅ ModuleCat.of R R) (t : N ⟶ P) (q : P ⟶ ModuleCat.of R R) : R :=
  (e.inv ≫ t ≫ q) (1 : R)

theorem coefficientInFrame_comm {R : Type u} [CommRing R] {N P : ModuleCat.{u} R}
    (e : N ≅ ModuleCat.of R R) (t : N ⟶ P) (q : P ⟶ ModuleCat.of R R) :
    t ≫ q = e.hom ≫ koszulCoefficient (coefficientInFrame e t q) := by
  let d := e.inv ≫ t ≫ q
  have he : d = koszulCoefficient (d (1 : R)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change d r = d (1 : R) * r
    have h := d.hom.map_smul r (1 : R)
    change d (r * 1) = r * d (1 : R) at h
    rwa [mul_one, mul_comm r] at h
  change t ≫ q = e.hom ≫ koszulCoefficient (d (1 : R))
  rw [← he]
  change t ≫ q = e.hom ≫ e.inv ≫ (t ≫ q)
  rw [Iso.hom_inv_id_assoc]

variable {X : Scheme.{u}} {A B M : X.Modules}
variable (a : A ⟶ M) (b : B ⟶ M) [Mono a] [Mono b]

/-- The branch-difference extension for two subsheaves of a scheme module,
with their pullback intersection and quotient by their sum as endpoints. -/
abbrev schemeExtension : TwoExtension (pullback a b) (node a b) :=
  extension a b

/-- A nonzero residue coefficient at a stalk with regularly intersecting
local branch equations detects a global branch-difference pushout. -/
theorem extension_yoneda_comp_ne_zero_of_stalk [HasExt.{w} X.Modules]
    (p : X)
    (eA : (stalkFunctor X p).obj A ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (eB : (stalkFunctor X p).obj B ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (eM : (stalkFunctor X p).obj M ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (x y c : X.presheaf.stalk p)
    (ha : (stalkFunctor X p).map a ≫ eM.hom = eA.hom ≫ koszulCoefficient x)
    (hb : (stalkFunctor X p).map b ≫ eM.hom = eB.hom ≫ koszulCoefficient y)
    (hx : IsLeftRegular x) (hxy : IsLeftRegular (x * y))
    (hy : ∀ r : X.presheaf.stalk p, x ∣ y * r → x ∣ r)
    {W : X.Modules} (t : pullback a b ⟶ W)
    (q : (stalkFunctor X p).obj W ⟶ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (ht : (stalkFunctor X p).map t ≫ q =
      (localComparison (stalkFunctor X p) a b eA eB eM x y ha hb hxy hy).leftIso.hom ≫
        koszulCoefficient c)
    (hnz : Ideal.Quotient.mk (Ideal.span ({x, y} : Set (X.presheaf.stalk p))) c ≠ 0) :
    (schemeExtension a b).yoneda.comp (Ext.mk₀ t) (add_zero 2) ≠ 0 :=
  extension_yoneda_comp_ne_zero_of_local (stalkFunctor X p) a b eA eB eM x y c
    ha hb hx hxy hy t q ht hnz

/-- Evaluate the coefficient on the induced left frame before reducing to
the node. A nonzero value detects a nonzero global Yoneda pushout. -/
theorem extension_yoneda_comp_ne_zero_of_stalk_value [HasExt.{w} X.Modules]
    (p : X)
    (eA : (stalkFunctor X p).obj A ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (eB : (stalkFunctor X p).obj B ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (eM : (stalkFunctor X p).obj M ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (x y : X.presheaf.stalk p)
    (ha : (stalkFunctor X p).map a ≫ eM.hom = eA.hom ≫ koszulCoefficient x)
    (hb : (stalkFunctor X p).map b ≫ eM.hom = eB.hom ≫ koszulCoefficient y)
    (hx : IsLeftRegular x) (hxy : IsLeftRegular (x * y))
    (hy : ∀ r : X.presheaf.stalk p, x ∣ y * r → x ∣ r)
    {W : X.Modules} (t : pullback a b ⟶ W)
    (q : (stalkFunctor X p).obj W ⟶ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (hnz : let e := (localComparison (stalkFunctor X p) a b eA eB eM x y ha hb hxy hy).leftIso
      Ideal.Quotient.mk (Ideal.span ({x, y} : Set (X.presheaf.stalk p)))
        (coefficientInFrame e ((stalkFunctor X p).map t) q) ≠ 0) :
    (schemeExtension a b).yoneda.comp (Ext.mk₀ t) (add_zero 2) ≠ 0 := by
  let e := (localComparison (stalkFunctor X p) a b eA eB eM x y ha hb hxy hy).leftIso
  exact extension_yoneda_comp_ne_zero_of_stalk a b p eA eB eM x y
    (coefficientInFrame e ((stalkFunctor X p).map t) q) ha hb hx hxy hy t q
    (coefficientInFrame_comm e ((stalkFunctor X p).map t) q) hnz

end HartshorneC.BranchSheaf
