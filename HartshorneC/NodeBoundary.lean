module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! The two connecting maps at a node, expressed in the Yoneda algebra.
The comparison works in an arbitrary abelian category. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace HartshorneC

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- A four-term exact sequence, with the middle image exhibited.
In the geometric application the end terms are O(Y) and O_Z(2Y). -/
structure TwoExtension (L Z : C) where
  B : C
  I : C
  D : C
  f : L ⟶ B
  g : B ⟶ I
  h : I ⟶ D
  k : D ⟶ Z
  fg : f ≫ g = 0
  hk : h ≫ k = 0
  left : (ShortComplex.mk f g fg).ShortExact
  right : (ShortComplex.mk h k hk).ShortExact

namespace TwoExtension

variable {L Z O W : C} (E : TwoExtension L Z)

def first : Ext.{w} Z E.I 1 := E.right.extClass

def second : Ext.{w} E.I L 1 := E.left.extClass

def yoneda : Ext.{w} Z L 2 := E.first.comp E.second rfl

def boundary (s : O ⟶ Z) : Ext.{w} O L 2 :=
  ((Ext.mk₀ s).comp E.first (zero_add 1)).comp E.second rfl

theorem boundary_eq (s : O ⟶ Z) :
    E.boundary s = (Ext.mk₀ s).comp E.yoneda (zero_add 2) :=
  Ext.comp_assoc _ _ _ (zero_add 1) rfl rfl

/-- A map of the two spliced sequences inducing the identity on the ends. -/
structure Comparison (F : TwoExtension L Z) where
  mapB : E.B ⟶ F.B
  mapI : E.I ⟶ F.I
  mapD : E.D ⟶ F.D
  comm_f : E.f ≫ mapB = F.f
  comm_g : E.g ≫ mapI = mapB ≫ F.g
  comm_h : E.h ≫ mapD = mapI ≫ F.h
  comm_k : mapD ≫ F.k = E.k

/-- The two resolutions give the same obstruction, without any choice
of signs for a separate cup product. -/
theorem yoneda_eq {F : TwoExtension L Z} (a : E.Comparison F) :
    E.yoneda = F.yoneda := by
  let l : ShortComplex.mk E.f E.g E.fg ⟶ ShortComplex.mk F.f F.g F.fg :=
    ShortComplex.homMk (𝟙 L) a.mapB a.mapI
      (by simpa using a.comm_f.symm) a.comm_g.symm
  let r : ShortComplex.mk E.h E.k E.hk ⟶ ShortComplex.mk F.h F.k F.hk :=
    ShortComplex.homMk a.mapI a.mapD (𝟙 Z)
      a.comm_h.symm (by simpa using a.comm_k)
  have hl : E.second.comp (Ext.mk₀ (𝟙 L)) (add_zero 1) =
      (Ext.mk₀ a.mapI).comp F.second (zero_add 1) :=
    E.left.extClass_naturality F.left l
  have hr : E.first.comp (Ext.mk₀ a.mapI) (add_zero 1) =
      (Ext.mk₀ (𝟙 Z)).comp F.first (zero_add 1) :=
    E.right.extClass_naturality F.right r
  rw [Ext.comp_mk₀_id] at hl
  rw [Ext.mk₀_id_comp] at hr
  unfold yoneda
  rw [hl, ← Ext.comp_assoc_of_second_deg_zero, hr]

/-- A class on the middle image that lifts across the first surjection
has zero boundary. This is the application of exactness to the overlap
cocycle. -/
theorem boundary_zero_of_lift {s : O ⟶ Z} (c : Ext.{w} O E.B 1)
    (hc : (Ext.mk₀ s).comp E.first (zero_add 1) = c.comp (Ext.mk₀ E.g) (add_zero 1)) :
    E.boundary s = 0 := by
  unfold boundary
  rw [hc, Ext.comp_assoc_of_second_deg_zero]
  have hz : (Ext.mk₀ E.g).comp E.second (zero_add 1) = 0 := E.left.comp_extClass
  rw [hz, Ext.comp_zero]

/-- If all dual classes are obtained by pushing out the extension, then
a nondegenerate pairing detects every nonzero section. -/
theorem zero_of_boundary_zero
    (detect : ∀ s : O ⟶ Z, s ≠ 0 → ∃ b : Ext.{w} Z W 2,
      (Ext.mk₀ s).comp b (zero_add 2) ≠ 0)
    (surj : ∀ b : Ext.{w} Z W 2, ∃ t : L ⟶ W,
      E.yoneda.comp (Ext.mk₀ t) (add_zero 2) = b)
    {s : O ⟶ Z} (hs : E.boundary s = 0) : s = 0 := by
  by_contra hn
  obtain ⟨b, hb⟩ := detect s hn
  obtain ⟨t, rfl⟩ := surj b
  apply hb
  rw [← Ext.comp_assoc_of_third_deg_zero, ← E.boundary_eq, hs, Ext.zero_comp]

end TwoExtension
end HartshorneC
