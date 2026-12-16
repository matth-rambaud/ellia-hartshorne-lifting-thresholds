module

public import HartshorneC.IncidencePrimeCurveEquations
public import HartshorneC.IncidencePrimeCurveRank
public import HartshorneC.FullPrimeCurveJets

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory IsLocalRing
open HartshorneC.Full

namespace HartshorneC.PrimeCurveTwist

variable {X Y : Scheme} {H M : X.Modules}

/-- An open on which the initial line bundle and the hyperplane bundle are
both trivialized. Their frames determine compatible frames in all degrees. -/
structure JetChart (M H : X.Modules) where
  openSet : X.Opens
  fixed : Frame M openSet
  ample : Frame H openSet

namespace JetChart

theorem exists_chart [Stacks.Ample.IsInvertibleModule X M]
    [Stacks.Ample.IsInvertibleModule X H] (x : X) :
    ∃ C : JetChart M H, x ∈ C.openSet := by
  obtain ⟨U, hU, ⟨m⟩⟩ := exists_frame M x
  obtain ⟨V, hV, ⟨h⟩⟩ := exists_frame H x
  exact ⟨⟨U ⊓ V, m.res (homOfLE inf_le_left), h.res (homOfLE inf_le_right)⟩, hU, hV⟩

def choose [Stacks.Ample.IsInvertibleModule X M]
    [Stacks.Ample.IsInvertibleModule X H] (x : X) :
    {C : JetChart M H // x ∈ C.openSet} :=
  ⟨(exists_chart x).choose, (exists_chart x).choose_spec⟩

/-- Value of a weight in the chosen frame of the hyperplane bundle. -/
def value (C : JetChart M H) (x : C.openSet) {d : ℕ}
    (a : Γ(WeightModule H d, ⊤)) : ResidueField (X.presheaf.stalk x.val) :=
  PrimeCurveRank.evaluate x (C.ample.weightEquation a)

/-- The first jet in the frame determined by the two line bundles. -/
def jet (C : JetChart M H) (f : X ⟶ Y) (x : C.openSet) {d : ℕ}
    (s : Γ(FormModule H M d, ⊤)) : Full.RelativeJetTarget f x.val :=
  Full.relativeJet f x.val ((X.presheaf.germ C.openSet x.val x.property).hom
    (C.fixed.formEquation C.ample s))

theorem weight_germ_eq_coord (C : JetChart M H) (x : C.openSet) {d : ℕ}
    (a : Γ(WeightModule H d, ⊤)) :
    (X.presheaf.germ C.openSet x.val x.property).hom (C.ample.weightEquation a) =
      ((C.ample.weight d).basis x).coord (((WeightModule H d).presheaf.Γgerm x.val).hom a) := by
  unfold Frame.weightEquation
  rw [← Frame.coord_germ]
  congr 1
  exact (WeightModule H d).presheaf.germ_res_apply (homOfLE le_top) x.val x.property a

theorem form_germ_eq_coord (C : JetChart M H) (x : C.openSet) {d : ℕ}
    (s : Γ(FormModule H M d, ⊤)) :
    (X.presheaf.germ C.openSet x.val x.property).hom (C.fixed.formEquation C.ample s) =
      ((C.fixed.form C.ample d).basis x).coord (((FormModule H M d).presheaf.Γgerm x.val).hom s) := by
  unfold Frame.formEquation
  rw [← Frame.coord_germ]
  congr 1
  exact (FormModule H M d).presheaf.germ_res_apply (homOfLE le_top) x.val x.property s

theorem value_ne_zero_iff_nonvanishing (C : JetChart M H) (x : C.openSet) {d : ℕ}
    (a : Γ(WeightModule H d, ⊤)) :
    C.value x a ≠ 0 ↔
      x.val ∈ Stacks.Ample.nonvanishingLocus (WeightModule H d) a := by
  let e := (C.ample.weight d).basis x
  let A := X.presheaf.stalk x.val
  let g := ((WeightModule H d).presheaf.Γgerm x.val).hom a
  rw [Stacks.Ample.mem_nonvanishingLocus_iff]
  unfold value PrimeCurveRank.evaluate
  change IsLocalRing.residue A ((X.presheaf.germ C.openSet x.val x.property).hom
    (C.ample.weightEquation a)) ≠ 0 ↔ _
  rw [C.weight_germ_eq_coord]
  change e.coord g ∉ RingHom.ker (IsLocalRing.residue A) ↔ _
  rw [IsLocalRing.ker_residue]
  apply not_congr
  symm
  have h := Stacks.NonvanishingPullback.mem_ideal_smul_top_iff_of_linearEquiv
    (maximalIdeal A) e.coord g
  rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h

theorem value_pow (C : JetChart M H) (x : C.openSet) {d : ℕ}
    (a : Γ(WeightModule H d, ⊤)) (e : ℕ) :
    C.value x (powWeight H a e) = C.value x a ^ e := by
  unfold value
  simp only [Frame.weightEquation_pow, PrimeCurveRank.evaluate, map_pow]

theorem jet_add (C : JetChart M H) (f : X ⟶ Y) (x : C.openSet) {d : ℕ}
    (s t : Γ(FormModule H M d, ⊤)) :
    C.jet f x (s + t) = C.jet f x s + C.jet f x t := by
  unfold jet
  rw [Frame.formEquation_add, map_add, map_add]

theorem jet_zero (C : JetChart M H) (f : X ⟶ Y) (x : C.openSet) {d : ℕ} :
    C.jet f x (0 : Γ(FormModule H M d, ⊤)) = 0 := by
  unfold jet
  rw [Frame.formEquation_zero, map_zero, map_zero]

theorem jet_powSmul (C : JetChart M H) (f : X ⟶ Y) (x : C.openSet) {d e p : ℕ}
    [CharP (X.presheaf.stalk x.val) p] (a : Γ(WeightModule H e, ⊤)) (s : Γ(FormModule H M d, ⊤)) :
    C.jet f x (smulForm H M s (powWeight H a p)) = C.value x a ^ p • C.jet f x s := by
  let A := X.presheaf.stalk x.val
  let B := Y.presheaf.stalk (f x.val)
  let _ : Algebra B A := (f.stalkMap x.val).hom.toAlgebra
  let g := (X.presheaf.germ C.openSet x.val x.property).hom
  unfold jet value PrimeCurveRank.evaluate
  rw [Frame.formEquation_smul, Frame.weightEquation_pow, map_mul, map_pow, mul_comm]
  exact PrimeCurveLocalJet.jet_pow_mul B A p
    (g (C.ample.weightEquation a)) (g (C.fixed.formEquation C.ample s))

/-- Changing the two frames multiplies the local equation in degree (d)
by (u v^d), where (u,v) are units independent of (d). -/
theorem exists_equation_transition (C D : JetChart M H) {x : X}
    (hx : x ∈ C.openSet) (hy : x ∈ D.openSet) :
    ∃ u v : X.presheaf.stalk x, IsUnit u ∧ IsUnit v ∧
      ∀ {d : ℕ} (s : Γ(FormModule H M d, ⊤)),
        (X.presheaf.germ C.openSet x hx).hom (C.fixed.formEquation C.ample s) =
          v ^ d * (u * (X.presheaf.germ D.openSet x hy).hom (D.fixed.formEquation D.ample s)) := by
  let W := C.openSet ⊓ D.openSet
  let i : W ⟶ C.openSet := homOfLE inf_le_left
  let j : W ⟶ D.openSet := homOfLE inf_le_right
  let w : W := ⟨x, hx, hy⟩
  let m := C.fixed.res i
  let m' := D.fixed.res j
  let h := C.ample.res i
  let h' := D.ample.res j
  let g := (X.presheaf.germ W x w.property).hom
  refine ⟨g (m.coord m'.generator), g (h.coord h'.generator), m.coord_change_unit m' w,
    h.coord_change_unit h' w, fun {d} s => ?_⟩
  have hl : g (m.formEquation h s) =
      (X.presheaf.germ C.openSet x hx).hom (C.fixed.formEquation C.ample s) := by
    change g ((C.fixed.res i).formEquation (C.ample.res i) s) = _
    rw [← Frame.formEquation_res]
    exact X.presheaf.germ_res_apply i x w.property _
  have hr : g (m'.formEquation h' s) =
      (X.presheaf.germ D.openSet x hy).hom (D.fixed.formEquation D.ample s) := by
    change g ((D.fixed.res j).formEquation (D.ample.res j) s) = _
    rw [← Frame.formEquation_res]
    exact X.presheaf.germ_res_apply j x w.property _
  rw [← hl, Frame.formEquation_change m m' h h', map_mul, map_mul, map_pow, hr]
  ring

end JetChart

end HartshorneC.PrimeCurveTwist
