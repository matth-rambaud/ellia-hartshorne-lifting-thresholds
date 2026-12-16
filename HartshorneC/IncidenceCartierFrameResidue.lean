module

public import HartshorneC.IncidenceCartierNodes
public import HartshorneC.NodeDuality

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Pointwise

namespace HartshorneC.BranchSheaf

universe u

theorem isRegular_pair_dvd_cancel {R : Type u} [CommRing R] {a b : R}
    (h : RingTheory.Sequence.IsRegular R [a, b]) (r : R) (hr : a ∣ b * r) : a ∣ r := by
  have hreg := (RingTheory.Sequence.isWeaklyRegular_cons_iff R a [b]).mp h.toIsWeaklyRegular
  have hb := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ b).mp hreg.2
  let J := a • (⊤ : Submodule R R)
  have eJ : J = Ideal.span {a} := by simp [J, ← Submodule.ideal_span_singleton_smul]
  let q := J.mkQ
  have hbr : q (b * r) = 0 := by
    change (Submodule.Quotient.mk (b * r) : R ⧸ J) = 0
    exact (Submodule.Quotient.mk_eq_zero J).mpr (eJ.symm ▸ Ideal.mem_span_singleton.mpr hr)
  have hzero : (q r : R ⧸ J) = q 0 := hb (by
    change b • q r = b • q 0
    rw [← map_smul, ← map_smul]
    simpa using hbr)
  have hmem : r ∈ J := (Submodule.Quotient.mk_eq_zero J).mp (hzero.trans (map_zero q))
  exact Ideal.mem_span_singleton.mp (eJ ▸ hmem)

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem rational_stalkClosedPointTo_onBase (f : X ⟶ Spec (.of k)) (g : Spec (.of k) ⟶ X)
    (hg : g ≫ f = 𝟙 _) (r : k) :
    (Scheme.stalkClosedPointTo g).hom
      (baseStalkScalar f (g (IsLocalRing.closedPoint k)) r) = r := by
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  have hcomp : X.presheaf.germ ⊤ (g c) (Opens.mem_top _) ≫ Scheme.stalkClosedPointTo g =
      g.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom := by
    have H : X.presheaf.germ ⊤ (g c) (Opens.mem_top _) ≫ g.stalkMap c =
        g.appTop ≫ (Spec (.of k)).presheaf.germ ⊤ c (Opens.mem_top _) :=
      g.germ_stalkMap ⊤ c (Opens.mem_top _)
    let e := (stalkClosedPointIso (.of k)).hom
    change _ ≫ (g.stalkMap c ≫ e) = _
    calc
      _ = (_ ≫ g.stalkMap c) ≫ e := (Category.assoc _ _ _).symm
      _ = (g.appTop ≫ (Spec (.of k)).presheaf.germ ⊤ c (Opens.mem_top _)) ≫ e :=
        congrArg (· ≫ e) H
      _ = _ := (Category.assoc _ _ _).trans
        (congrArg (g.appTop ≫ ·) (germ_stalkClosedPointIso_hom (.of k)))
  have hval : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ (g c) (Opens.mem_top _) ≫ Scheme.stalkClosedPointTo g = 𝟙 _ := by
    rw [hcomp, ← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, hg]
    simp
  exact congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of k => h.hom r) hval

theorem ker_rational_stalkClosedPointTo (g : Spec (.of k) ⟶ X) :
    RingHom.ker (Scheme.stalkClosedPointTo g).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (g (IsLocalRing.closedPoint k))) := by
  rw [RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot (R := k)]
  exact IsLocalRing.maximalIdeal_comap _

end HartshorneC.BranchSheaf
