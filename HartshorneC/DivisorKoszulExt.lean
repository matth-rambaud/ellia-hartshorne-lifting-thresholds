module

public import HartshorneC.NodeBoundary
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace HartshorneC.TwoExtension

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {L Z W : C} (E : TwoExtension L Z)

/-- If the term before the right endpoint is projective, a pushout of the
Yoneda class vanishes precisely when its coefficient factors across the
left injection. -/
theorem yoneda_comp_eq_zero_iff [Projective E.D] (t : L ⟶ W) :
    E.yoneda.comp (Ext.mk₀ t) (add_zero 2) = 0 ↔
      ∃ z : E.B ⟶ W, E.f ≫ z = t := by
  rw [TwoExtension.yoneda, Ext.comp_assoc_of_third_deg_zero]
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ E.right W
      (E.second.comp (Ext.mk₀ t) (add_zero 1)) (rfl : 1 + 1 = 2) ht
    have h₀ : E.second.comp (Ext.mk₀ t) (add_zero 1) = 0 := by
      rw [← ha, Ext.eq_zero_of_projective a, Ext.comp_zero]
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ E.left W
      (Ext.mk₀ t) (add_zero 1) h₀
    obtain ⟨z, rfl⟩ := (Ext.mk₀_bijective E.B W).surjective b
    refine ⟨z, (Ext.mk₀_bijective L W).injective ?_⟩
    exact (Ext.mk₀_comp_mk₀ E.f z).symm.trans hb
  · rintro ⟨z, rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    have hz : E.second.comp ((Ext.mk₀ E.f).comp (Ext.mk₀ z) (zero_add 0))
        (add_zero 1) = 0 := E.left.extClass_comp_assoc (Ext.mk₀ z)
    rw [hz, Ext.comp_zero]

/-- The two short exact sequences obtained by applying an exact functor. -/
def map {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    TwoExtension (F.obj L) (F.obj Z) where
  B := F.obj E.B
  I := F.obj E.I
  D := F.obj E.D
  f := F.map E.f
  g := F.map E.g
  h := F.map E.h
  k := F.map E.k
  fg := by rw [← F.map_comp, E.fg, F.map_zero]
  hk := by rw [← F.map_comp, E.hk, F.map_zero]
  left := E.left.map_of_exact F
  right := E.right.map_of_exact F

/-- Yoneda composition is compatible with transporting the extension by an
exact functor. -/
theorem map_yoneda {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    E.yoneda.mapExactFunctor F = (E.map F).yoneda := by
  unfold TwoExtension.yoneda TwoExtension.first TwoExtension.second
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
  rfl

/-- For a stalk or another exact localization, nonfactorization of the
local coefficient proves that the global pushout class is nonzero. -/
theorem yoneda_comp_ne_zero_of_map
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [Projective ((E.map F).D)] (t : L ⟶ W)
    (ht : ¬ ∃ z : F.obj E.B ⟶ F.obj W, F.map E.f ≫ z = F.map t) :
    E.yoneda.comp (Ext.mk₀ t) (add_zero 2) ≠ 0 := by
  intro hz
  apply ht
  apply ((E.map F).yoneda_comp_eq_zero_iff (F.map t)).mp
  have h := congrArg (Ext.mapExactFunctor F) hz
  simpa only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    E.map_yoneda F, Ext.mapExactFunctor_zero] using h

/-- A comparison of the two short exact sequences acts on the Yoneda class
by pushout at the left endpoint and pullback at the right endpoint. -/
theorem yoneda_naturality {L' Z' : C} (E' : TwoExtension L' Z')
    (a : L ⟶ L') (b : Z ⟶ Z') (mB : E.B ⟶ E'.B) (mI : E.I ⟶ E'.I)
    (mD : E.D ⟶ E'.D)
    (hf : E.f ≫ mB = a ≫ E'.f) (hg : E.g ≫ mI = mB ≫ E'.g)
    (hh : E.h ≫ mD = mI ≫ E'.h) (hk : E.k ≫ b = mD ≫ E'.k) :
    E.yoneda.comp (Ext.mk₀ a) (add_zero 2) =
      (Ext.mk₀ b).comp E'.yoneda (zero_add 2) := by
  let l : ShortComplex.mk E.f E.g E.fg ⟶ ShortComplex.mk E'.f E'.g E'.fg :=
    ShortComplex.homMk a mB mI hf.symm hg.symm
  let r : ShortComplex.mk E.h E.k E.hk ⟶ ShortComplex.mk E'.h E'.k E'.hk :=
    ShortComplex.homMk mI mD b hh.symm hk.symm
  have hl : E.second.comp (Ext.mk₀ a) (add_zero 1) =
      (Ext.mk₀ mI).comp E'.second (zero_add 1) := E.left.extClass_naturality E'.left l
  have hr : E.first.comp (Ext.mk₀ mI) (add_zero 1) =
      (Ext.mk₀ b).comp E'.first (zero_add 1) := E.right.extClass_naturality E'.right r
  unfold TwoExtension.yoneda
  rw [Ext.comp_assoc_of_third_deg_zero, hl, ← Ext.comp_assoc_of_second_deg_zero, hr]
  exact Ext.comp_assoc _ _ _ (zero_add 1) rfl rfl

/-- Nonvanishing after a compatible comparison with an isomorphic right
endpoint detects nonvanishing of the original pushout class. -/
theorem yoneda_comp_ne_zero_of_comparison
    {L' Z' W' : C} (E' : TwoExtension L' Z')
    (a : L ⟶ L') (b : Z ≅ Z') (t : L ⟶ W) (t' : L' ⟶ W') (q : W ⟶ W')
    (hcompare : E.yoneda.comp (Ext.mk₀ a) (add_zero 2) =
      (Ext.mk₀ b.hom).comp E'.yoneda (zero_add 2))
    (ht : t ≫ q = a ≫ t')
    (hnz : E'.yoneda.comp (Ext.mk₀ t') (add_zero 2) ≠ 0) :
    E.yoneda.comp (Ext.mk₀ t) (add_zero 2) ≠ 0 := by
  intro hz
  have hh : (Ext.mk₀ b.hom).comp (E'.yoneda.comp (Ext.mk₀ t') (add_zero 2)) (zero_add 2) = 0 := by
    rw [← Ext.comp_assoc_of_third_deg_zero, ← hcompare, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, ← ht, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
      hz, Ext.zero_comp]
  apply hnz
  have hinv := congrArg (fun c => (Ext.mk₀ b.inv).comp c (zero_add 2)) hh
  rw [Ext.mk₀_comp_mk₀_assoc, b.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] at hinv
  exact hinv

end HartshorneC.TwoExtension
