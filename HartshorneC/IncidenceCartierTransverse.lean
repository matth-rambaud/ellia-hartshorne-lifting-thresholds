module

public import HartshorneC.IncidenceCartierRadical

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC.LabelledSurface

open HartshorneC.Configuration HartshorneC.BranchSheaf

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)

theorem stalk_dvd_cancel (x : projectiveHypersurface q)
    {a b : (projectiveHypersurface q).presheaf.stalk x}
    (ha : IdealSheafData.stalk F.leftIdeal x = Ideal.span {a})
    (hb : IdealSheafData.stalk F.rightIdeal x = Ideal.span {b})
    (s : (projectiveHypersurface q).presheaf.stalk x) (h : a ∣ b * s) : a ∣ s := by
  by_cases hx : ∃ n, F.nodeStalkPoint n = x
  · obtain ⟨n, rfl⟩ := hx
    let f := surfaceMap q
    have := F.surface.smooth
    have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
    have := (isRegular_of_smooth_over_field f).isRegularLocalRing_stalk (F.nodeStalkPoint n)
    have hd : ringKrullDim ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n)) = 2 :=
      (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f _ (F.node_isClosed n)).symm.trans
        (smooth_local_dimension 2 f _)
    have hsum : Ideal.span {a} ⊔ Ideal.span {b} = IsLocalRing.maximalIdeal _ := by
      rw [← ha, ← hb]
      exact F.product_line_ideals_stalk_sup_eq_maximalIdeal n
    exact isRegular_pair_dvd_cancel (isRegular_pair_of_maximalIdeal_eq hd hsum) s h
  · have hOff : x ∉ Set.range (fun n : NodeLabel ι =>
        (F.s n ≫ F.line (.inl n.1.1)) (IsLocalRing.closedPoint k)) := by
      rintro ⟨n, hn⟩
      exact hx ⟨n, (F.nodeStalkPoint_eq_left n).trans hn⟩
    rcases F.product_line_ideals_stalk_eq_top_off_nodes x hOff with hA | hB
    · have hunit := Ideal.span_singleton_eq_top.mp (ha.symm.trans hA)
      exact hunit.dvd
    · have hunit := Ideal.span_singleton_eq_top.mp (hb.symm.trans hB)
      obtain ⟨c, hc⟩ := h
      refine ⟨↑hunit.unit⁻¹ * c, ?_⟩
      calc
        s = ↑hunit.unit⁻¹ * (b * s) := by
          rw [← mul_assoc, show (↑hunit.unit⁻¹ : (projectiveHypersurface q).presheaf.stalk x) * b = 1
            from hunit.unit.inv_val, one_mul]
        _ = a * (↑hunit.unit⁻¹ * c) := by rw [hc]; ac_rfl

/-- In every affine chart, the second branch equation is a nonzerodivisor
modulo the first branch equation. -/
theorem affine_dvd_cancel (U : (projectiveHypersurface q).affineOpens)
    {a b : Γ(projectiveHypersurface q, U.val)}
    (ha : F.leftIdeal.ideal U = Ideal.span {a})
    (hb : F.rightIdeal.ideal U = Ideal.span {b})
    (s : Γ(projectiveHypersurface q, U.val)) (h : a ∣ b * s) : a ∣ s := by
  let j := F.leftIdeal.subschemeι
  rw [← Ideal.mem_span_singleton, ← ha, ← F.leftIdeal.ker_subschemeι_app U]
  change j.app U.val s = 0
  apply TopCat.Presheaf.section_ext F.leftIdeal.subscheme.sheaf
  intro y hy
  let x := j y
  have hx : x ∈ U.val := hy
  let e := ((projectiveHypersurface q).presheaf.germ U.val x hx).hom
  change F.leftIdeal.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) y hy (j.app U.val s) =
    F.leftIdeal.subscheme.presheaf.germ (j ⁻¹ᵁ U.val) y hy 0
  rw [map_zero, ← j.germ_stalkMap_apply U.val y hx s]
  change (F.leftIdeal.subschemeι.stalkMap y).hom (e s) = 0
  have hL : IdealSheafData.stalk F.leftIdeal x = Ideal.span {e a} := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ U hx, ha, Ideal.map_span, Set.image_singleton]
  have hR : IdealSheafData.stalk F.rightIdeal x = Ideal.span {e b} := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ U hx, hb, Ideal.map_span, Set.image_singleton]
  have hs : e a ∣ e b * e s := by
    rw [← map_mul]
    exact map_dvd e h
  have hc := Ideal.mem_span_singleton.mpr (F.stalk_dvd_cancel x hL hR (e s) hs)
  have hj : RingHom.ker (F.leftIdeal.subschemeι.stalkMap y).hom = Ideal.span {e a} := by
    rw [← stalkIdeal_ker_eq_ker_stalkMap, Scheme.IdealSheafData.ker_subschemeι]
    exact hL
  exact RingHom.mem_ker.mp (hj.symm ▸ hc)

end HartshorneC.LabelledSurface
