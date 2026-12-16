module

public import HartshorneC.IncidenceCartierFrames

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HartshorneC

theorem stalkIdeal_sup {X : Scheme} (I J : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk (I ⊔ J) x =
      IdealSheafData.stalk I x ⊔ IdealSheafData.stalk J x := by
  obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
  simp only [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hx, Scheme.IdealSheafData.ideal_sup]
  exact Ideal.map_sup _ _ _

namespace LabelledSurface

open HartshorneC.Configuration

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)

theorem sumIdeal_stalk_isRadical (x : projectiveHypersurface q) :
    (IdealSheafData.stalk (F.leftIdeal ⊔ F.rightIdeal) x).IsRadical := by
  rw [stalkIdeal_sup]
  by_cases hx : ∃ n, F.nodeStalkPoint n = x
  · obtain ⟨n, rfl⟩ := hx
    rw [show IdealSheafData.stalk F.leftIdeal (F.nodeStalkPoint n) ⊔
      IdealSheafData.stalk F.rightIdeal (F.nodeStalkPoint n) = _ from
      F.product_line_ideals_stalk_sup_eq_maximalIdeal n]
    exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.isRadical
  · have hOff : x ∉ Set.range (fun n : NodeLabel ι =>
        (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k)) := by
      rintro ⟨n, hn⟩
      exact hx ⟨n, (F.nodeStalkPoint_eq_left n).trans hn⟩
    rcases F.product_line_ideals_stalk_eq_top_off_nodes x hOff with h | h
    · rw [show IdealSheafData.stalk F.leftIdeal x = ⊤ from h, top_sup_eq]
      exact fun _ _ => trivial
    · rw [show IdealSheafData.stalk F.rightIdeal x = ⊤ from h, sup_top_eq]
      exact fun _ _ => trivial

/-- Every affine section of the sum ideal has radical membership. -/
theorem sumIdeal_affine_isRadical (U : (projectiveHypersurface q).affineOpens) :
    ((F.leftIdeal ⊔ F.rightIdeal).ideal U).IsRadical := by
  let I := F.leftIdeal ⊔ F.rightIdeal
  let j := I.subschemeι
  intro t ht
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ht
  change t ∈ I.ideal U
  have hzero : j.app U.val (t ^ n) = 0 := by
    rw [← I.ker_subschemeι_app U] at hn
    exact hn
  rw [← I.ker_subschemeι_app U]
  change j.app U.val t = 0
  apply TopCat.Presheaf.section_ext I.subscheme.sheaf
  intro x hx
  change I.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) x hx (j.app U.val t) =
    I.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) x hx 0
  rw [map_zero, ← j.germ_stalkMap_apply U.val x hx t]
  change (I.subschemeι.stalkMap x).hom ((projectiveHypersurface q).presheaf.germ U.val
    (j x) hx t) = 0
  rw [← RingHom.mem_ker, ← stalkIdeal_ker_eq_ker_stalkMap I.subschemeι x,
    Scheme.IdealSheafData.ker_subschemeι]
  apply F.sumIdeal_stalk_isRadical (j x)
  refine Ideal.mem_radical_iff.mpr ⟨n, ?_⟩
  have hx' : j x ∈ U.val := hx
  change ((projectiveHypersurface q).presheaf.germ U.val (j x) hx').hom t ^ n ∈ _
  rw [← map_pow, IdealSheafData.stalk_eq_map_germ I _ U hx']
  exact Ideal.mem_map_of_mem _ hn

end LabelledSurface

end HartshorneC
