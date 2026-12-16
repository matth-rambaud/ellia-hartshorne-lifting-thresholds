module

public import HartshorneC.WittCover
public import HartshorneC.DivisorWittImageGluing

/-! Gluing affine image ideals, including the affine charts disjoint from the special fibre. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.IdealSheaf

namespace HartshorneC.WittCurve

universe u v w

set_option backward.isDefEq.respectTransparency false

private theorem eq_top_of_map_eq_top_of_nilpotent_ker {A B : Type*}
    [CommRing A] [CommRing B] (r : A →+* B) (hr : Function.Surjective r)
    (hn : ∀ a, r a = 0 → IsNilpotent a) (I : Ideal A) (hI : I.map r = ⊤) :
    I = ⊤ := by
  obtain ⟨a, ha, he⟩ := (Ideal.mem_map_iff_of_surjective r hr).mp
    (show (1 : B) ∈ I.map r by rw [hI]; trivial)
  have h := (hn (1 - a) (by rw [map_sub, map_one, he, sub_self])).isUnit_one_sub
  exact I.eq_top_of_isUnit_mem ha (by simpa using h)

variable {S T T₀ C : Scheme.{u}} [IsAffine S] [T.IsSeparated]
  (p : T ⟶ S) (ρ : T₀ ⟶ T) [IsClosedImmersion ρ]
  (j : C ⟶ T₀) [IsClosedImmersion j]
  {J : Type v} {K : Type w} [Finite J] [Finite K]
  (U : J → T.affineOpens) (V : K → T.affineOpens)
  (hU : (⨆ a, (Sum.elim U V a).val) = ⊤)
  (hV : ∀ b, (j ≫ ρ) ⁻¹ᵁ (V b).val = ⊥)
  (I : ∀ a, Ideal Γ(T, (U a).val))

private theorem ideal_ker_eq_top_of_empty_preimage {W : T₀.affineOpens}
    (hW : j ⁻¹ᵁ W.val = ⊥) : j.ker.ideal W = ⊤ := by
  rw [j.ker_apply W]
  have h : Subsingleton Γ(C, j ⁻¹ᵁ W.val) := hW ▸ inferInstance
  exact (Ideal.eq_top_iff_one _).mpr (by
    change (j.app W.val).hom 1 = 0
    exact h.elim ..)

private theorem flat_quotient_top {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ((Ideal.Quotient.mk (⊤ : Ideal B)).comp f).Flat := by
  let g := (Ideal.Quotient.mk (⊤ : Ideal B)).comp f
  let : Algebra A (B ⧸ (⊤ : Ideal B)) := g.toAlgebra
  have : Module.Free A (B ⧸ (⊤ : Ideal B)) := Module.Free.of_subsingleton _ _
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

include hU hV in
/-- The good chart ideals can be glued using compatibility on their full affine
intersections. The charts disjoint from the special fibre carry the unit ideal. -/
theorem exists_flat_closed_image_glued_of_split_cover
    (hn : ∀ (W : T.affineOpens) a, (ρ.app W.val).hom a = 0 → IsNilpotent a)
    (hc : ∀ a b,
      (I a).map (T.presheaf.map (homOfLE (inf_le_left :
        (U a).val ⊓ (U b).val ≤ (U a).val)).op).hom =
      (I b).map (T.presheaf.map (homOfLE (inf_le_right :
        (U a).val ⊓ (U b).val ≤ (U b).val)).op).hom)
    (hflat : ∀ a, ((Ideal.Quotient.mk (I a)).comp (p.appLE ⊤ (U a).val le_top).hom).Flat)
    (hred : ∀ a, (I a).map (ρ.app (U a).val).hom =
      j.ker.ideal ⟨ρ ⁻¹ᵁ (U a).val, (U a).property.preimage ρ⟩) :
    ∃ (Z : Scheme.{u}) (m : Z ⟶ T) (s : C ⟶ Z),
      IsClosedImmersion m ∧ Flat (m ≫ p) ∧ IsPullback j s ρ m := by
  let A (a : J ⊕ K) : T.affineOpens := Sum.elim U V a
  let L : ∀ a : J ⊕ K, Ideal Γ(T, (A a).val) := fun a => by
    cases a with
    | inl a => exact I a
    | inr b => exact ⊤
  have hdisjoint (a : J) (b : K) (W : T.affineOpens)
      (ha : W.val ≤ (U a).val) (hb : W.val ≤ (V b).val) :
      (I a).map (T.presheaf.map (homOfLE ha).op).hom = ⊤ := by
    let r := (ρ.app W.val).hom
    apply eq_top_of_map_eq_top_of_nilpotent_ker r (ρ.app_surjective W.val W.property) (hn W)
    rw [Ideal.map_map, ← CommRingCat.hom_comp, ρ.naturality (homOfLE ha).op,
      CommRingCat.hom_comp, ← Ideal.map_map, hred a]
    have hm : (⟨ρ ⁻¹ᵁ W.val, W.property.preimage ρ⟩ : T₀.affineOpens) ≤
        ⟨ρ ⁻¹ᵁ (U a).val, (U a).property.preimage ρ⟩ := ρ.preimage_mono ha
    have he := j.ker.map_ideal hm
    exact he.trans (ideal_ker_eq_top_of_empty_preimage j
      (W := ⟨ρ ⁻¹ᵁ W.val, W.property.preimage ρ⟩)
      (bot_unique (((j ≫ ρ).preimage_mono hb).trans_eq (hV b))))
  apply exists_flat_closed_image_glued p ρ j A hU L
  · intro a b W hW ha hb
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change (I a).map _ = (I b).map _
        have hle : W ≤ (U a).val ⊓ (U b).val := le_inf ha hb
        rw [← map_restrict_comp hle inf_le_left, ← map_restrict_comp hle inf_le_right, hc]
      | inr b => simpa [A, L, Ideal.map_top] using hdisjoint a b ⟨W, hW⟩ ha hb
    | inr a =>
      cases b with
      | inl b => simpa [A, L, Ideal.map_top] using (hdisjoint b a ⟨W, hW⟩ hb ha).symm
      | inr b => simp [L, Ideal.map_top]
  · intro a
    cases a with
    | inl a => exact hflat a
    | inr b => exact flat_quotient_top _
  · intro a
    cases a with
    | inl a => exact hred a
    | inr b =>
      change (⊤ : Ideal Γ(T, (V b).val)).map _ = _
      rw [Ideal.map_top]
      exact (ideal_ker_eq_top_of_empty_preimage j
        (W := ⟨ρ ⁻¹ᵁ (V b).val, (V b).property.preimage ρ⟩) (hV b)).symm

#print axioms exists_flat_closed_image_glued_of_split_cover

end HartshorneC.WittCurve
